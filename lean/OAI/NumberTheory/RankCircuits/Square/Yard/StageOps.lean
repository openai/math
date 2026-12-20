/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Yard.Stage
public import OAI.NumberTheory.RankCircuits.HX.DescPi
public import OAI.NumberTheory.RankCircuits.HX.RollOps

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Yard.Stage

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {A B : κC.Wire} {X Y : C.Obj}
  (s : Stage A X) (t : Stage B Y)

abbrev prod : Stage (Knobs.prod A B) (X ×ₕ Y) :=
  .ofProj (s.src ×ₕ t.src) (s.proj.prod t.proj)

@[legal] theorem legal_prod : Legal (@prod G _ C) := by unfold prod; legal

theorem pull_prod (U : X.Sub) (V : Y.Sub) :
    (s.prod t).pull (U.prod V) = (s.pull U).prod (t.pull V) := by
  change ((s.proj.prod t.proj).preimage _).zone =
    ((s.proj.preimage U).prod (t.proj.preimage V)).zone
  congr 1
  ext; simp

theorem prod_bot :
    (s.prod t).pull ⊥ = (s.pull ⊥).prod (t.pull ⊥) := by
  rw [← pull_prod]
  congr 1

theorem prod_top :
    (s.prod t).pull ⊤ = (s.pull ⊤).prod (t.pull ⊤) := by
  rw [← pull_prod]
  congr 1

theorem Good.prod {s : Stage A X} {t : Stage B Y} (hs : s.Good) (ht : t.Good) :
    (s.prod t).Good := by
  change (s.proj.prod t.proj).Surjective
  intro o y
  obtain ⟨a,ha⟩ := hs y.fst
  obtain ⟨b,hb⟩ := ht y.snd
  exact ⟨a.pair b, by simp [ha,hb]⟩

theorem maps_fst : (s.prod t).Maps s (Knobs.fst A B) (Hom.fst X Y) :=
  ⟨.fst s.src t.src, by
    change s.proj.comp (Hom.fst s.src t.src) = (Hom.fst ..).comp (s.proj.prod t.proj)
    ext; simp⟩

theorem maps_snd : (s.prod t).Maps t (Knobs.snd A B) (Hom.snd X Y) :=
  ⟨.snd s.src t.src, by
    change t.proj.comp (Hom.snd s.src t.src) = (Hom.snd ..).comp (s.proj.prod t.proj)
    ext; simp⟩

theorem maps_inl : s.Maps (s.prod t) (Knobs.inl A B) (Hom.inl X Y) :=
  ⟨.inl s.src t.src, by
    change (s.proj.prod t.proj).comp (Hom.inl s.src t.src) = _
    ext <;> simp⟩

theorem maps_inr : t.Maps (s.prod t) (Knobs.inr A B) (Hom.inr X Y) :=
  ⟨.inr s.src t.src, by
    change (s.proj.prod t.proj).comp (Hom.inr s.src t.src) = _
    ext <;> simp⟩

section

variable {I : NSA.Obj.{0}} [G.Small I] {W : I → κC.Wire} {M : I → C.Obj}
  (P : ∀ i, Stage (W i) (M i))

abbrev pi : Stage (Knobs.pi W) (Πₕ i, M i) :=
  .ofProj (Πₕ i, (P i).src) (Hom.block fun i => (P i).proj)

omit [G.Small I] in
@[legal] theorem legal_pi : Legal (@pi G _ C) := by unfold pi; legal

theorem pull_pi (U : ∀ i, (M i).Sub)
    (hw : Legal W := by legal) (hm : Legal M := by legal) (hp : Legal P := by legal)
    (hu : Legal U := by legal) :
    (pi P).pull (Sub.pi U) = Zone.pi fun i => (P i).pull (U i) := by
  change ((Hom.block fun i => (P i).proj).preimage _).zone = _
  rw [Hom.preimage_block_pi, Sub.zone_pi]
  rfl

theorem pi_bot
    (hw : Legal W := by legal) (hm : Legal M := by legal) (hp : Legal P := by legal) :
    (pi P).pull ⊥ = Zone.pi fun i => (P i).pull ⊥ := by
  simpa using pull_pi P (fun _ => ⊥)

theorem pi_top
    (hw : Legal W := by legal) (hm : Legal M := by legal) (hp : Legal P := by legal) :
    (pi P).pull ⊤ = Zone.pi fun i => (P i).pull ⊤ := by
  simpa (disch := licit) using pull_pi P (fun _ => ⊤)

theorem good_pi (h : ∀ i, (P i).Good)
    (hw : Legal W := by legal) (hm : Legal M := by legal) (hp : Legal P := by legal) :
    (pi P).Good := by
  change (Hom.block fun i => (P i).proj).Surjective
  rw [← Hom.range_eq_top_iff, Hom.range_block]
  simp (disch := licit) only [fun i => (h i).range, Sub.pi_top]

theorem maps_eval (i : I)
    (hw : Legal W := by legal) (hm : Legal M := by legal) (hp : Legal P := by legal) :
    (pi P).Maps (P i) (Knobs.eval W i) (Hom.eval M i) :=
  ⟨.eval (fun j => (P j).src) i, by
    change (P i).proj.comp (Hom.eval (fun j => (P j).src) i) =
      (Hom.eval M i).comp (Hom.block fun j => (P j).proj)
    ext; simp (disch := licit)⟩

theorem maps_single (i : I)
    (hw : Legal W := by legal) (hm : Legal M := by legal) (hp : Legal P := by legal) :
    (P i).Maps (pi P) (Knobs.single W i) (Hom.single M i) := by
  have h := Descends.single (fun j => (P j).src) i
  refine ⟨h,?_⟩
  change (Hom.block fun j => (P j).proj).comp h.hom = _
  have g : h.hom = Hom.single (fun j => (P j).src) i :=
    Descends.hom_single (i := i) (A := fun j => (P j).src)
  rw [g]
  ext x j
  by_cases e : j = i
  · subst j; simp (disch := licit)
  · simp (disch := first | assumption | licit)

end

theorem Good.dim_roll [C.Rolls] {s : Stage A X} (hs : s.Good)
    (U : X.Sub) (b : G.R) :
    (U.roll b).dim = ((s.pull U).roll b).leak (s.pull ⊥) := by
  unfold pull
  have e (R S : s.src.Sub) : (R.zone.roll b).leak S.zone = (R.roll b).leak S := by
    rw [← Sub.leak_zone,Sub.zone_roll,Zone.leak_eq, Zone.leak_eq,
      sup_assoc, sup_eq_right.mpr S.lo]
  rw [e, ← s.proj.leak_image,
    s.proj.image_roll, hs.image_preimage, Sub.leak_bot]

end Yard.Stage
end OAI.NumberTheory.RankCircuits.Square
