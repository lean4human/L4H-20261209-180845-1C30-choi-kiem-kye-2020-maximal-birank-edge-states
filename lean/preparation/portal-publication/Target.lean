import Mathlib

open scoped ComplexConjugate ComplexOrder

abbrev CKK64Matrix (n : ℕ) := Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ

/-- Read a paper index, which starts at 1, from a zero-based phase vector. -/
noncomputable def ckk64PhaseAt {n : ℕ} (a : Fin n → ℂ) (j : ℕ) : ℂ :=
  if h : j - 1 < n then a ⟨j - 1, h⟩ else 1

/-- Entries of the paper's cycle block, including its size-two version. -/
noncomputable def ckk64PEntry (d : ℕ) (z : ℕ → ℂ) (i j : ℕ) : ℂ :=
  if i = j then (if d = 2 then 1 else 2)
  else if j = i + 1 then z j / z i
  else if i = j + 1 then z j / z i
  else if i = 0 ∧ j + 1 = d then z j
  else if j = 0 ∧ i + 1 = d then (z i)⁻¹
  else 0

def ckk64AlphaUpper (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (k / 2)).map fun j => (j + 1, k - j)

def ckk64BetaUpper (n l : ℕ) : List (ℕ × ℕ) :=
  (List.range ((n - l + 1) / 2)).map fun j => (l + j, n - j)

def ckk64BlockIndices (upper : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  upper ++ upper.reverse.map Prod.swap

noncomputable def ckk64BlockPhase {n : ℕ} (a : Fin n → ℂ)
    (upper : List (ℕ × ℕ)) (j : ℕ) : ℂ :=
  if j < upper.length then 1
  else
    match (ckk64BlockIndices upper)[j]? with
    | some p => (ckk64PhaseAt a p.2)⁻¹ * ckk64PhaseAt a p.1
    | none => 1

noncomputable def ckk64BlockEntry {n : ℕ} (a : Fin n → ℂ)
    (upper : List (ℕ × ℕ)) (scale : ℂ) (row col : Fin n × Fin n) : ℂ :=
  let indices := ckk64BlockIndices upper
  let rr := (row.1.val + 1, row.2.val + 1)
  let cc := (col.1.val + 1, col.2.val + 1)
  if rr ∈ indices ∧ cc ∈ indices then
    scale * ckk64PEntry indices.length (ckk64BlockPhase a upper)
      (indices.idxOf rr) (indices.idxOf cc)
  else 0

/-- The direct sum of blocks defining the partial transpose in Section 6. -/
noncomputable def ckk64RhoGamma {n : ℕ} (a b : Fin n → ℂ) (r : ℝ) : CKK64Matrix n :=
  fun row col =>
    (if row.1 = row.2 ∧ row = col then (r : ℂ) else 0)
      + ckk64BlockEntry a [(1, 2)] 1 row col
      + ckk64BlockEntry a [(1, 3)] 2 row col
      + (∑ k ∈ Finset.range (n + 1),
          if 4 ≤ k then ckk64BlockEntry a (ckk64AlphaUpper k) 1 row col else 0)
      + (∑ l ∈ Finset.range (n + 1),
          if 2 ≤ l ∧ l + 3 ≤ n then ckk64BlockEntry b (ckk64BetaUpper n l) 1 row col else 0)
      + (if 3 < n then ckk64BlockEntry b [(n - 2, n)] 2 row col else 0)
      + ckk64BlockEntry b [(n - 1, n)] 1 row col

def ckk64PartialTranspose {n : ℕ} (A : CKK64Matrix n) : CKK64Matrix n :=
  fun (i, j) (k, l) => A (k, j) (i, l)

noncomputable def ckk64Rho {n : ℕ} (a b : Fin n → ℂ) (r : ℝ) : CKK64Matrix n :=
  ckk64PartialTranspose (ckk64RhoGamma a b r)

/-- The principal block of the constructed operator on the diagonal basis vectors. -/
noncomputable def ckk64D {n : ℕ} (a b : Fin n → ℂ) (r : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j =>
    if i = j then (r : ℂ)
    else if i.val = 0 then (if j.val = 2 then 2 else 1) * conj (a j)
    else if j.val = 0 then (if i.val = 2 then 2 else 1) * a i
    else if j.val + 1 = n then (if i.val + 3 = n then 2 else 1) * b i
    else if i.val + 1 = n then (if j.val + 3 = n then 2 else 1) * conj (b j)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ i.val + 2 = j.val ∨ j.val + 2 = i.val then
      if i.val + j.val + 1 ≤ n then a i * conj (a j) else b i * conj (b j)
    else 0

noncomputable def ckk64Tensor {n : ℕ} (x y : Fin n → ℂ) : (Fin n × Fin n) → ℂ :=
  fun ij => Matrix.vecMulVec x y ij.1 ij.2

def ckk64InRange {n : ℕ} (A : CKK64Matrix n) (v : (Fin n × Fin n) → ℂ) : Prop :=
  v ∈ LinearMap.range A.mulVecLin

def ckk64PPT {n : ℕ} (A : CKK64Matrix n) : Prop :=
  A.PosSemidef ∧ (ckk64PartialTranspose A).PosSemidef

def ckk64Edge {n : ℕ} (A : CKK64Matrix n) : Prop :=
  ∀ x y : Fin n → ℂ, x ≠ 0 → y ≠ 0 →
    ¬ (ckk64InRange A (ckk64Tensor x y) ∧
      ckk64InRange (ckk64PartialTranspose A) (ckk64Tensor (fun i => conj (x i)) y))

def ckk64Admissible {n : ℕ} (a b : Fin n → ℂ) : Prop :=
  (∀ i, ‖a i‖ = 1 ∧ ‖b i‖ = 1) ∧
    ckk64PhaseAt a 1 = 1 ∧ ckk64PhaseAt b n = 1 ∧
    ∀ i j : Fin n, i < j → (a i)⁻¹ * a j ≠ (b i)⁻¹ * b j

def ckk64LargestRoot {n : ℕ} (a b : Fin n → ℂ) (r : ℝ) : Prop :=
  (ckk64D a b r).det = 0 ∧ ∀ s : ℝ, (ckk64D a b s).det = 0 → s ≤ r

def ckk64SimpleRoot {n : ℕ} (a b : Fin n → ℂ) (r : ℝ) : Prop :=
  ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun s : ℝ => (ckk64D a b s).det.re) d r

/-- The nonemptiness in Choi–Kiem–Kye Conjecture 6.4, using the Section 6 construction. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ (a b : Fin n → ℂ) (r : ℝ),
    ckk64Admissible a b ∧ ckk64LargestRoot a b r ∧ ckk64SimpleRoot a b r ∧ 1 < r ∧
    ckk64PPT (ckk64Rho a b r) ∧ ckk64Edge (ckk64Rho a b r) ∧ ckk64Rho a b r ≠ 0 ∧
    Matrix.rank (ckk64Rho a b r) = n * n - 1 ∧
    Matrix.rank (ckk64PartialTranspose (ckk64Rho a b r)) = n * n - 2 * n + 3
