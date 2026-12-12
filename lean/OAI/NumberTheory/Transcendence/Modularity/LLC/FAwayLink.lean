module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.FLocalMark
public import OAI.NumberTheory.Transcendence.Modularity.LLC.FFrames
public import OAI.NumberTheory.Transcendence.Modularity.EC.Degree

/-! # Links at infinite level

Scale an away transition matrix by 1/N with N prime to q, so its
inverse is integral. Given unique compatible hom at every finite
level, there is a single one valid at all levels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing


variable {q : Nat.Primes} {d : ℕ} {k : Type} [Field k]
variable {m m' n n' : DLvl q d}
variable (g : Away q)

namespace Scale

lemma exists_rep :
    ∃ (N : ℕ) (c : ℚˣ), 0 < N ∧ c.val = N ∧ WholeAd (central c⁻¹ * g.val)⁻¹ ∧ ¬ q.val ∣ N := by
  obtain ⟨N,c,hN,hc,hg,hd⟩ := exists_wholeAd_inv g.val
  exact ⟨N,c,hN,hc,hg,hd q (by simp)⟩

def den : ℕ := (exists_rep g).choose
def factor : ℚˣ := (exists_rep g).choose_spec.choose
def scaled : GLAd := central (factor g)⁻¹ * g.val

lemma den_pos : 0 < den g := (exists_rep g).choose_spec.choose_spec.1
lemma factor_val : (factor g).val = den g := (exists_rep g).choose_spec.choose_spec.2.1
lemma whole_inv : WholeAd (scaled g)⁻¹ := (exists_rep g).choose_spec.choose_spec.2.2.1
lemma den_good : ¬ q.val ∣ den g := (exists_rep g).choose_spec.choose_spec.2.2.2

lemma here : scaled g q = (central (factor g) q)⁻¹ := by
  simp [scaled]

lemma here_K : scaled g q ∈ GLq.K q := by
  rw [here, inv_mem_iff, central_nat_mem_K q _ _ (factor_val g)]
  exact den_good g


lemma at_level (m : DLvl q d) : ∃ n : DLvl q d, Scaled m n (scaled g) := by
  obtain ⟨n,hs,hd⟩ := exists_scaled m (whole_inv g)
  exact ⟨⟨n,m.safe.mono hs.le,(hd q (here_K g)).trans m.depth⟩,hs⟩

lemma reach {g : Away q} (hs : Scaled m n (scaled g)) : Reach m n g :=
  (dom_central_mul _).mp hs.dom

def matrix : ColMat := (whole_inv g).mat

lemma localMat_matrix (p : Nat.Primes) :
    localMat p (matrix g) = den g • ((g.val p)⁻¹).val := by
  rw [matrix, WholeAd.localMat_mat, scaled, mul_inv_rev, map_inv, inv_inv,
    ← central_comm, central_local, factor_val, Rat.cast_natCast, Nat.cast_smul_eq_nsmul]
  rfl

end Scale

open Scale

/-- Uniform link condition. -/
structure AwayLink (A B : Markings q d k) (φ : A.E.Hom B.E) : Prop where
  basic {m n : DLvl q d} (hs : Scaled m n (scaled g)) :
    BasicLinks (A.atLevel n) (B.atLevel m) hs φ
  deg : (GLAd.detAbs (scaled g)).val = φ.degree

namespace AwayLink

variable {g} {A B : Markings q d k} {φ : A.E.Hom B.E}

lemma degree_good (h : AwayLink g A B φ) : ¬ q.val ∣ φ.degree :=
  (mem_K_of_degree (whole_inv g) q φ.degree h.deg).mp (here_K g)


private lemma of_deeper {u : GLAd}
    (hs : Scaled m n u) (hs' : Scaled m' n' u)
    (hm : m ≤ m') (hn : n ≤ n')
    (hl : BasicLinks (A.atLevel n') (B.atLevel m') hs' φ) :
    BasicLinks (A.atLevel n) (B.atLevel m) hs φ := by
  have h := (BasicLinks.restrict_source hn hs).mpr (hl.restrict_target hm)
  exact h.cast (A.restrict hn) (B.restrict hm)

lemma exists_link (A B : Markings q d k) (g : Away q)
    (exists_finite : ∀ {m n : DLvl q d} (hs : Scaled m n (scaled g)),
      ∃! φ : A.E.Hom B.E, BasicLinks (A.atLevel n) (B.atLevel m) hs φ ∧
        (GLAd.detAbs (scaled g)).val = φ.degree) :
    ∃ φ, AwayLink g A B φ := by
  let m : DLvl q d := default
  obtain ⟨n,hs⟩ := at_level g m
  obtain ⟨φ,⟨_,hd⟩,hu⟩ := exists_finite hs
  refine ⟨φ,⟨?_,hd⟩⟩
  intro m' n' hs'
  obtain ⟨l,h⟩ := at_level g (m ⊔ m')
  let t := (n ⊔ n') ⊔ l
  have ht := h.mono_right (show l ≤ t from le_sup_right)
  obtain ⟨ψ,⟨hψ,hψd⟩,_⟩ := exists_finite ht
  rw [← hu ψ ⟨of_deeper hs ht le_sup_left (le_sup_left.trans le_sup_left) hψ,hψd⟩]
  exact of_deeper hs' ht le_sup_right (le_sup_right.trans le_sup_left) hψ


open scoped Matrix in
lemma markP (hl : AwayLink g A B φ) {p : Nat.Primes} (h : p ≠ q) (r : ℕ) (x) :
    φ.pt (A.markP h r (Col.mod _ x)) =
      B.markP h r (Col.mod _ (matrix g *ᵥ x)) := by
  obtain ⟨m,hm⟩ := Markings.level_pow d h r
  obtain ⟨_,hs⟩ := at_level g m
  exact Markings.markP_link hs (hl.basic hs).marking h r hm x

end AwayLink

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
