module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Sheets

/-!
# Auxiliary escrows
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
namespace Voice
open Arc Filter Topology
variable {R ε μ : ℝ}

end Voice

namespace Arc
variable [SurfaceTheorem]

lemma Legal.mass_bounds (hx : D.Legal m X) (ht : D.Formula T) :
    D.mass T X ∈ Set.Icc 0 (len N E) := by
  obtain ⟨_,i,hi⟩ := hx.exists_at
  rw [hi.weight hx ht]
  exact ⟨Rule.weight_nonneg .., (Rule.weight_mono _ ht.le _).trans (Rule.weight_full _ _ hi.pos).le⟩

lemma Legal.short_nn (hx : D.Legal m X) (ht : D.Formula T) (hu : D.Formula U) :
    0 ≤ D.short T U X :=
  sub_nonneg.mpr (hx.weigh_mono (ht.inf hu) ht inf_le_left)

end Arc

/-- Put a pair with an empty-panel machine on one side into a plus machine. -/
abbrev Machine.Emb.tie (m : Machine D.P) (B : Shape) :
    (m.pair (Panel D.P B)).Emb (m.plus B) :=
  ⟨.refl _, ⟨Sum.elim id Empty.elim, by
    rintro (i|e) (j|e) h <;> first | exact congrArg _ h | exact Empty.elim e,
    by rintro (i|e); rfl; exact Empty.elim e⟩⟩

namespace Voice
open Arc
variable {R ε μ : ℝ}

namespace Coil
variable (c : V.Coil J δ n) (b : V.Stamp q (1+H/n))

abbrev note (T : Rule m E) :=
  D.scroll (c.bank m b) (c.long H) (T.extend (c.port m))

end Coil

namespace Season
variable {c : V.Coil J δ n}
variable (s : Season c m X F R ε μ H q)
variable (b : V.Stamp q (1+H/n))

lemma port_free : D.Free (c.port m) :=
  (D.free_plus ..).trans (D.free_plus ..)

include s in
lemma legal : D.Legal m X := s.roomy.plus_left

variable [SurfaceTheorem]

lemma proceedsL (ht : D.Formula T) :
    D.mass (c.note b T) (s.before R) ≤
      (D.mass T X + μ*len N E) * M.crop J.pos (R+ε) := by
  obtain ⟨h,_,f,e⟩ := s.reapL b
  refine (h.bound f s.legalL (ht.extend (c.port m))).trans ?_
  rw [e,s.legalL.mass_extend port_free ht,
    show (s.before R).submatrix (c.port m).a (c.port m).a = X by rfl]
  exact le_of_eq (by ring)

lemma proceedsR (ht : D.Formula T) :
    D.mass (c.note b T) (s.before (1-ε)) = c.balance b X F T :=
  (s.legalR.scroll_shift (ht.extend (.plus m c.B)) (D.free_plus _ J) s.right_base
    (b.bank (sndA m.A c.B)) _).1

omit [SurfaceTheorem] in
include s in
lemma moved :
    D.Legal m (ModeShift X F (δ/(1-ε))) :=
  (s.after_project (1-ε)) ▸ s.rightC.post.restrict (c.starboard m)

lemma proceeds_post (ht : D.Formula T) :
    (D.mass T (ModeShift X F (δ/(1-ε))) - μ*len N E) * M.crop J.pos ε ≤
      D.mass ((c.note b T).fat (c.p m)) (s.after (1-ε)) := by
  let i := (Machine.Emb.tie m c.B).trans (D.climb _ J)
  have f : D.Free i :=
    (D.free_of_surj (.tie m c.B) (fun k => ⟨.inl k,rfl⟩)).trans s.free
  have e : (s.after (1-ε)).submatrix i.a i.a =
      M.attach (ModeShift X F (δ/(1-ε))) 0 (M.cushion ε q c.R 0) := s.base _
  have bd := s.moved.mass_bounds ht
  refine le_trans ?_ (detached_shift s.rightC.post ht f e (b.bank (.refl _)) _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.reapR b).2.1 bd.1)
  rw [sub_mul,mul_sub,← mul_assoc _ μ,mul_comm _ μ]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bd.2 s.fine.le) (Real.rpow_nonneg s.ep.le _))

include s in
lemma balance_nn (ht : D.Formula T) : 0 ≤ c.balance b X F T :=
  (s.proceedsR b ht) ▸
    (s.legalR.mass_bounds (scroll_formula (ht.extend (c.port m)) _ _)).1

end Season
end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
