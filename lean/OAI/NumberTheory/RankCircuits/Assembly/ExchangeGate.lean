/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Via

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology


open HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Exchange

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}

theorem gate (X : V.Flag) (u : V.Sub) (t : ℝˢ) {k : ℝˢ} (hk : 0 < k)
    (mk : G.Mod k := by score_mod) :
    (X + u.flag.scale k mk).cut t = X.cut t ⊔ X.cut (t-k) ⊓ u := by
  apply le_antisymm
  · apply Flag.cut_add_le.mpr
    intro x y h
    rw [Flag.cut_scale hk, Sub.cut_flag]
    split_ifs with p q
    · simp
    · rw [inf_top_eq]
      rw [div_le_iff₀ hk] at q
      exact (X.antitone (by trop : t ≤ x)).trans le_sup_left
    · rw [not_lt,div_le_one hk] at p
      exact (inf_le_inf_right _ (X.antitone (by trop : t-k ≤ x))).trans le_sup_right
  apply sup_le
  · have h := Flag.le_cut_add (X:=X) (Y:=u.flag.scale k) (by simp : t ≤ t + 0)
    rw [Flag.cut_scale hk] at h
    simpa [not_lt_of_ge zero_le_one] using h
  · have h := Flag.le_cut_add (X:=X) (Y:=u.flag.scale k) (by simp : t ≤ t-k+k)
    rw [Flag.cut_scale hk] at h
    simpa [hk.ne',not_le_of_gt one_pos] using h

theorem kernel (u : V ≃ₕ W) (A A' : V.Sub) {B B' : W.Sub} (b : B ≤ B') :
    (Hom.inl _ _).preimage (A.prod B ⊔ (A'.prod B') ⊓ u.graph)
      = A ⊔ u.symm.image B ⊓ A' := by
  rw [u.image_symm]
  ext x
  simp [Sub.mem_sup]
  constructor
  · rintro ⟨p,⟨a,i⟩,q,⟨⟨a',_⟩,e⟩,h⟩
    have s := congrArg El.snd h
    simp at s
    refine ⟨p.fst,a,q.fst,⟨?_,a'⟩,by simpa using congrArg El.fst h⟩
    rw [e,eq_neg_of_add_eq_zero_right s]
    exact B.neg_mem i
  · rintro ⟨p,a,q,⟨i,a'⟩,rfl⟩
    exact ⟨p.pair (-(u q)), by simp [a,i], q.pair (u q), by simp [a',b i], by ext <;> simp⟩

theorem projection (u : V ≃ₕ W) (A A' : V.Sub) (B B' : W.Sub) :
    (Hom.snd _ _).image (A.prod B ⊔ (A'.prod B') ⊓ u.graph)
      = B ⊔ u.image A' ⊓ B' := by
  rw [Hom.image_sup]
  congr 1
  · ext x; simp [Hom.mem_image]
    constructor
    · rintro ⟨p,⟨_,b⟩,rfl⟩; exact b
    · intro b; exact ⟨El.pair 0 x,by simp [b]⟩
  · ext; simp [Hom.mem_image]
    constructor
    · rintro ⟨p,⟨⟨a,b⟩,e⟩,rfl⟩; exact ⟨⟨_,a,e⟩,b⟩
    · rintro ⟨⟨p,a,rfl⟩,b⟩; exact ⟨p.pair (u p), by simp [a,b]⟩
