module

public import OAI.NumberTheory.Langlands.Hyper.Acyclic
import OAI.NumberTheory.Langlands.Hyper.Sub

/-!
# Refinement calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  {M : Sys k C} {V : Coeff k C}

namespace Res

/-- A map into a locally acyclic complex becomes nullhomotopic after refinement. -/
lemma refine_acyclic (h : Acyclic J V) (R : Res J L) (f : Cycle R.toCoeff V 0) :
    ∃ S : Res J L, ∃ a : S.Map R, (f.pre a.hom).Null := by
  let S : Res J L :=
    { toCoeff := f.fiber
      ε := R.ε.pre f.fiberFst
      surj := by
        intro X x
        refine (R.surj x).bind ?_
        rintro Y u ⟨y,dy,ey⟩
        refine (h (f.app Y y) (by rw [f.comm, dy, map_zero])).mono ?_
        rintro Z v ⟨z,hz⟩
        refine ⟨(R.res v y,z), ?_, ?_⟩
        · rw [f.fiber_d]
          simp [R.d_res, dy, hz, f.natural]
        · change R.ε.app Z (R.res v y) = _
          rw [ε_res, ey, L.res_comp]
      acyclic := by
        rintro X ⟨x,y⟩ hxy ex
        have dx : (R.dg X).d x = 0 := congrArg Prod.fst hxy
        have dy : f.app X x - (V.dg X).d y = 0 := congrArg Prod.snd hxy
        refine (R.acyclic x dx ex).bind ?_
        rintro Y u ⟨z,dz⟩
        refine (h (f.app Y z - V.res u y) ?_).mono ?_

        · rw [map_sub, f.comm, dz, ← f.natural, V.d_res, ← map_sub, dy, map_zero]
        rintro Z v ⟨w,dw⟩
        refine ⟨(R.res v z,w), Prod.ext ?_ ?_⟩
        · change (R.dg Z).d (R.res v z) = R.res _ x
          rw [R.d_res, dz, R.res_comp]
        · change f.app Z (R.res v z) - (V.dg Z).d w = V.res _ y
          rw [dw, map_sub, f.natural, V.res_comp, sub_sub_cancel] }
  exact ⟨S, ⟨f.fiberFst, fun _ _ => rfl⟩, f.fiber_null⟩

variable [CharZero k]

/-- Two maps of resolutions commuting on augmentation become homotopic after refinement. -/
lemma refine_parallel (R : Res J L) (T : Res J M) (f g : Cycle R.toCoeff T.toCoeff 0)
    (h : ∀ X x, T.ε.app X (f.app X x) = T.ε.app X (g.app X x)) :
    ∃ S : Res J L, ∃ a : S.Map R, ((f - g).pre a.hom).Null := by
  have hK : Acyclic J T.ε.ker.coeff := by
    intro X x hx
    refine (T.fill x.val (congrArg Subtype.val hx) x.property).mono ?_
    rintro _ _ ⟨y,hy,ey⟩
    exact ⟨⟨y,ey⟩, Subtype.ext hy⟩
  let r := T.ε.ker.lift (f - g) (by
    intro X x
    change T.ε.app X (f.app X x - g.app X x) = 0
    rw [map_sub, h, sub_self])
  obtain ⟨S,a,ha⟩ := refine_acyclic hK R r
  exact ⟨S, a, ha.post T.ε.ker.incl⟩

lemma refine_parallel_post (R : Res J L) (T : Res J M)
    (f g : Cycle R.toCoeff T.toCoeff 0)
    (h : ∀ X x, T.ε.app X (f.app X x) = T.ε.app X (g.app X x))
    {m : ℤ} (p : Cycle T.toCoeff V m) :
    ∃ S : Res J L, ∃ a : S.Map R, ((p.pre f - p.pre g).pre a.hom).Null := by
  obtain ⟨S,a,ha⟩ := refine_parallel R T f g h
  refine ⟨S,a,?_⟩
  convert (ha.post p).cast (add_zero m) using 1
  ext
  simp

/-- Lift a source map to resolutions after refinement. -/
lemma refine_lift (R : Res J L) (T : Res J M) (g : Cycle (L.single 0) (M.single 0) 0) :
    ∃ S : Res J L, Nonempty (S.Map R) ∧
      ∃ f : Cycle S.toCoeff T.toCoeff 0,
        ∀ X x, T.ε.app X (f.app X x) = g.app X (S.ε.app X x) := by
  let l := R.toCoeff.fst T.toCoeff
  let r := R.toCoeff.snd T.toCoeff
  let K := ((T.ε.pre r) - g.pre (R.ε.pre l)).ker
  have mem (X) (v) : v ∈ K.s X ↔ T.ε.app X v.2 = g.app X (R.ε.app X v.1) := sub_eq_zero
  let S : Res J L :=
    { toCoeff := K.coeff
      ε := R.ε.pre (l.pre K.incl)
      surj := by
        intro X x
        refine ((R.surj x).and (T.surj (g.app X x))).mono ?_
        rintro Y u ⟨⟨y,dy,ey⟩,⟨z,dz,ez⟩⟩
        refine ⟨⟨(y,z), (mem ..).mpr ?_⟩, Subtype.ext (Prod.ext dy dz), ey⟩
        change T.ε.app Y z = g.app Y (R.ε.app Y y)
        rw [ez, ey]; exact g.natural u _
      acyclic := by
        intro X x hx ex
        change R.ε.app X x.val.1 = 0 at ex
        have ex' : T.ε.app X x.val.2 = 0 := by
          rw [(mem ..).mp x.property, ex, map_zero]
        have hx' := congrArg Subtype.val hx
        refine ((R.fill x.val.1 (congrArg Prod.fst hx') ex).and
          (T.fill x.val.2 (congrArg Prod.snd hx') ex')).mono ?_
        rintro Y _ ⟨⟨y,dy,ey⟩,⟨z,dz,ez⟩⟩
        refine ⟨⟨(y,z), (mem ..).mpr ?_⟩, Subtype.ext (Prod.ext dy dz)⟩
        change T.ε.app Y z = g.app Y (R.ε.app Y y)
        rw [ez, ey, map_zero] }
  refine ⟨S, ⟨⟨l.pre K.incl, fun _ _ => rfl⟩⟩, r.pre K.incl, ?_⟩
  exact fun X x => (mem X x.val).mp x.property

lemma common (R T : Res J L) : ∃ S : Res J L, Nonempty (S.Map R) ∧ Nonempty (S.Map T) :=
  let ⟨S,h,f,hf⟩ := refine_lift R T (.id _)
  ⟨S, h, ⟨⟨f,hf⟩⟩⟩

end Res

end OAI.NumberTheory.Langlands.Hyper
