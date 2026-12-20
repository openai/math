/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Tailgate
public import OAI.NumberTheory.RankCircuits.Crystal.Seal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

/-- Actor matrix lift to main station. -/
abbrev mainActor (A : ActorMat z.E) : z.main.mat := z.mainLift (awaken z.E A)
lemma mainActor_clone : NF.Clones z.mainActor := z.mainLift_clone.comp (awaken_clone _)

/-- Local actor action. -/
@[internal] def mobile (u : Roving z.E) : z.main.Cabs :=
  Cab.rove (opack fun i => z.mainActor (u i))

@[legal] theorem legal_mobile : Legal z.mobile := by
  legal_intro J u hu
  obtain ⟨u,rfl⟩ := hu.internal
  apply lit
  standardize
  exact ⟨_,fun _ => rfl⟩

@[simp] lemma mobile_apply (u : Roving z.E) (i σ) :
    z.mobile u i σ = z.mainActor (u i) := by standardize; rfl

lemma mobile_one : z.mobile 1 = 1 := by
  apply Cab.ext; intros
  rw [mobile_apply,roving_one,Cab.one_apply,z.mainActor_clone.one]

lemma mobile_mul (u v : Roving z.E) : z.mobile (u*v) = z.mobile u * z.mobile v := by
  apply Cab.ext; intros
  rw [Cab.mul_apply,mobile_apply,mobile_apply,mobile_apply,roving_mul,z.mainActor_clone.mul]

variable {p : HPrime} {u : Roving z.E}

lemma mobile_ignites (h : Poised p u) : (z.mobile u).Ignites p := by
  intro i e σ
  rw [mobile_apply]
  exact z.mainActor_clone.neutral (h _ e)

lemma vert_ignites (hp : Harbor z.E p) {A : ActorMat z.E} (h : Varnish z.E A) :
    (Cab.vert (z.mainActor A)).Ignites p := by
  intro i e σ
  rw [Cab.vert_apply]
  exact z.mainActor_clone.neutral ((h.2.2 i.p (e.symm ▸ hp)).neutral)

lemma mainActor_sub (A B : ActorMat z.E) :
    z.mainActor (A-B) = z.mainActor A - z.mainActor B := by
  have g := z.mainActor_clone.add (A-B) B
  standardize with g
  exact (eq_sub_iff_add_eq.mpr <| g.symm.trans <| by rw [sub_add_cancel])


variable [PlaceAPI]

lemma lensDrive_seal {s t} (r : z.main.Road s t p) (hp : Harbor z.E p)
    (e : (s.t + t.t / p.num) * p.log ≤ₐ[z.main.sharp.v] z.main.fare p sealDepth)
    (hu : Poised p u) {A B : ActorMat z.E} (h : Seal p u A B) :
    z.main.lensDrive s t p (Cab.vert (z.mainActor B)) * z.main.lensDrive s t p (z.mobile u)
      = z.main.lensDrive s t p (Cab.vert (z.mainActor A)) := by
  have b := z.vert_ignites hp h.2.1
  have w := z.mobile_ignites hu
  rw [← z.main.lensDrive_mul r b w]
  refine z.main.lensDrive_close r (b.mul w) (z.vert_ignites hp h.1) e ?_
  intro i eq σ
  rw [Cab.mul_apply,Cab.vert_apply,Cab.vert_apply,mobile_apply,
    ← z.mainActor_clone.mul, ← z.mainActor_sub]
  exact z.mainActor_clone.capped (by standardize; positivity) (h.2.2 i eq)

end OAI.NumberTheory.RankCircuits.Archive
