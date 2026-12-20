module

public import OAI.NumberTheory.Transcendence.Geo.Topos.KilledBy
public import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodShift
import OAI.NumberTheory.Transcendence.Geo.Topos.GermMap

/-!
# An elementary Yoneda principle for hypercohomology

We will use extension by zero of a free rank one constant. This
represents sections; to identify a natural map on cohomology it
suffices to evaluate on its tautological class, as in
`Generator.yoneda` below. We give chain-level proofs avoiding
derived categories.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD

open CxSh
open Function (Injective Surjective Bijective)

variable {S : Site} {A : CxSh S} {B : CxSh S} {C : CxSh S} {D : CxSh S}
variable {U : Sh S} {l : ℕ} {i j : ℤ}

abbrev h (U : Sh S) (A : CxSh S) (i : ℤ) := (A.cochains U).H i

def hm (U : Sh S) (f : A.Hom B) (i : ℤ) : h U A i →+ h U B i :=
  (f.onCochains U).H i

lemma hm_comp (U : Sh S) (f : A.Hom B) (g : B.Hom C) (i : ℤ) (x : h U A i) :
    hm U (g.comp f) i x = hm U g i (hm U f i x) := by
  simp [hm, Hom.onCochains_comp]

lemma hm_bij {f : A.Hom B} (hf : f.Qiso) : Bijective (hm U f i) :=
  hf.onCochains U i

structure Good (l : ℕ) (A : CxSh S) : Prop where
  kill : A.KilledBy l
  bdd : A.BoundedBelow

lemma Good.god (h : Good l A) : Good l A.god := ⟨h.kill.god, h.bdd.god⟩

/-- Concrete criterion for a strict free generator. -/
structure Generator (l : ℕ) (U : Sh S) (A : CxSh S) (i : ℤ) where
  x : (A.sectionCx U).E i
  sub (p : S.pt) : Subsingleton (U p)
  basis (p : S.pt) (u : U p) : ∃ e : (A.stalk p).E i ≃+ ZMod l,
    e ((A.sectionEval U p u).f i x) = 1
  zero (p : S.pt) {j : ℤ} (off : ¬(j = i ∧ Nonempty (U p))) :
    Subsingleton ((A.stalk p).E j)

namespace Generator

variable (g : Generator l U A i)
include g

lemma isGE : A.IsGE i :=
  fun p _ hj => g.zero p (fun h => ne_of_lt hj h.1)

lemma cycle : (A.sectionCx U).Cycle g.x :=
  (Cx.cycle_iff rfl _).mpr (section_ext (fun p _ =>
    (g.zero p (fun h => (show i+1 ≠ i by omega) h.1)).elim _ _))

@[elab_as_elim]
lemma ind {p : S.pt} {P : (j : ℤ) → (A.stalk p).E j → Prop} (j : ℤ)
    (z : (A.stalk p).E j)
    (zero : ∀ j, P j 0)
    (mul : ∀ (u : U p) (n : ℤ), P i (n • (A.sectionEval U p u).f i g.x)) :
    P j z := by
  by_cases w : j = i ∧ Nonempty (U p)
  · obtain ⟨rfl, ⟨u⟩⟩ := w
    obtain ⟨e, he⟩ := g.basis p u
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (e z)
    have : z = n • (A.sectionEval U p u).f _ g.x := e.injective (by rw [map_zsmul, he]; simp [hn])
    exact this.symm ▸ mul u n
  · rw [(g.zero p w).elim z 0]
    exact zero _

lemma good : Good l A := by
  refine ⟨killedBy_iff.mpr fun p => Cx.killedBy_iff.mpr (fun j z => ?_), g.isGE.boundedBelow⟩
  induction j, z using g.ind with
  | zero => exact smul_zero _
  | mul u => obtain ⟨e,_⟩ := g.basis p u; exact e.injective (by simp [nsmul_eq_mul])

lemma represent (hB : B.KilledBy l) (y : (B.sectionCx U).E i)
    (hy : (B.sectionCx U).Cycle y) :
    ∃ f : A.Hom B, (f.onSection U).f i g.x = y := by
  classical
  let := hB.scalar
  have exists_graded (p : S.pt) :
      ∃ f : (j : ℤ) → (A.stalk p).E j →+ (B.stalk p).E j,
        ∀ u, f i ((A.sectionEval U p u).f i g.x) = (B.sectionEval U p u).f i y := by
    by_cases e : Nonempty (U p)
    · obtain ⟨u⟩ := e
      obtain ⟨a, ha⟩ := g.basis p u
      refine ⟨Function.update 0 i
        ((LinearMap.toSpanSingleton (ZMod l) _ ((B.sectionEval U p u).f i y)).toAddMonoidHom.comp
          a.toAddMonoidHom), fun v => ?_⟩
      rw [(g.sub p).elim v u, Function.update_self]
      simp [ha]
    · exact ⟨0, fun u => (e ⟨u⟩).elim⟩
  choose f hf using exists_graded
  have comm (p : S.pt) (j) (z : (A.stalk p).E j) :
      ∀ {k} (a : j+1=k), (B.stalk p).d a (f p j z) = f p k ((A.stalk p).d a z) := by
    induction j, z using g.ind with
    | zero => simp
    | mul u n =>
      intro k a
      simp [hf, (Cx.cycle_iff a _).mp hy, (Cx.cycle_iff a _).mp g.cycle]
  refine ⟨⟨fun p => ⟨f p, fun a z => comm p _ z a⟩, ?_⟩, section_ext hf⟩
  refine fun j => Sheets.map_of_enough_germs fun p z => ?_
  dsimp only
  induction j, z using g.ind with
  | zero j =>
    obtain ⟨V, v, _⟩ := (A.sheets j).exists_good (p := p) 0
    exact ⟨V, v, _, rfl, Sheets.good_zero _ _, (Sheets.good_zero _ _).congr fun _ _ => (map_zero _).symm⟩
  | mul u n =>
    obtain ⟨V,v,s,hs,rfl⟩ := U.sheets.exists_good u
    exact ⟨V,v, _, rfl, (A.map_sectionEval g.x hs).zsmul n,
      ((B.map_sectionEval y hs).zsmul n).congr (fun _ _ => by simp only [Pi.smul_apply]; rw [map_zsmul, hf])⟩

lemma ext {a b : A.Hom B}
    (h : (a.onSection U).f i g.x = (b.onSection U).f i g.x) : a = b := by
  ext p j z
  induction j, z using g.ind with
  | zero => simp
  | mul => rw [map_zsmul, map_zsmul, ← Hom.eval_onSection, h]; rfl

def xi : h U A i := (A.intoCochains U).H i ((A.sectionCx U).cl g.x)

lemma hm_xi (a : A.Hom B) :
    hm U a i g.xi =
      (B.intoCochains U).H i ((B.sectionCx U).cl ((a.onSection U).f i g.x)) := by
  rw [hm, xi, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Hom.intoCochains]
  simp [g.cycle]

lemma yoneda_surj (hB : Good l B) (y : h U B.god i) :
    ∃ f : A.Hom B.god, hm U f i g.xi = y := by
  obtain ⟨y, rfl⟩ := (B.god_intoCochains_qiso hB.bdd U i).2 y
  obtain ⟨y, hy, rfl⟩ := Cx.cl_surj y
  obtain ⟨f, hf⟩ := g.represent hB.god.kill y hy
  exact ⟨f, by rw [g.hm_xi, hf]⟩

end Generator

@[simp]
lemma hm_zero (U : Sh S) (i : ℤ) : hm U (0 : A.Hom B) i = 0 := by simp [hm]

lemma hm_add (U : Sh S) (f g : A.Hom B) (i : ℤ) :
    hm U (f + g) i = hm U f i + hm U g i := by
  rw [hm, Hom.onCochains_add, Cx.Hom.add_H]; rfl

lemma hm_sub (U : Sh S) (f g : A.Hom B) (i : ℤ) :
    hm U (f - g) i = hm U f i - hm U g i := by
  rw [eq_sub_iff_add_eq, ← hm_add, sub_add_cancel]

lemma acyclic (ha : ∀ p, (A.stalk p).Acyclic) : Subsingleton (h U A i) := by
  have e : (0 : A.Hom A).Qiso :=
    fun p j => ⟨fun _ _ _ => (ha p j).elim .., fun _ => ⟨0,(ha p j).elim ..⟩⟩
  exact ⟨fun _ _ => (hm_bij e).1 (by rw [hm_zero]; rfl)⟩

namespace Generator
variable (g : Generator l U A i)
include g

private lemma yoneda_boundary (hB : B.KilledBy l) (f : A.Hom B)
    (hf : (B.sectionCx U).Bdry ((f.onSection U).f i g.x))
    (V : Sh S) (x : h V A j) : hm V f j x = 0 := by
  obtain ⟨y, hy⟩ := (Cx.bdry_iff (sub_add_cancel i 1) _).mp hf
  let y' : ((fiber.zeroPath B).sectionCx U).E (i-1) :=
    (fiber.pack _ U).f _ (Cx.fiber.mk y 0)
  let π : (fiber.zeroPath B).Hom B := fiber.π _
  have ep : (π.onSection U).f _ y' = y := rfl
  have hb : (fiber.zeroPath B).KilledBy l :=
    killedBy_iff.mpr fun p => Cx.killedBy_iff.mpr fun k z =>
      Cx.fiber.ext ((hB.stalk p).eq k _) ((hB.stalk p).eq _ _)
  obtain ⟨p, hp⟩ := g.represent hb (Cx.d _ (sub_add_cancel i 1) y')
    ((Cx.cycle_iff rfl _).mpr (Cx.d_d ..))
  have e : f = π.comp p := by
    apply g.ext
    change _ = (π.onSection U).f _ ((p.onSection U).f _ g.x)
    rw [hp, ← Cx.Hom.comm, ep, hy]
  rw [e, hm_comp, (acyclic (fiber.acyclic_zeroPath B)).elim (hm V p j x) 0, map_zero]

lemma yoneda_hom (hB : Good l B) {a b : A.Hom B}
    (e : hm U a i g.xi = hm U b i g.xi)
    (V : Sh S) (x : h V A j) : hm V a j x = hm V b j x := by
  rw [← sub_eq_zero, ← AddMonoidHom.sub_apply, ← hm_sub]
  apply (hm_bij (B.augment_qiso hB.bdd)).1
  rw [← hm_comp, map_zero]
  apply g.yoneda_boundary hB.god.kill
  rw [← Cx.cl_eq_zero (g.cycle.map _)]
  apply (B.god_intoCochains_qiso hB.bdd U i).1
  rw [map_zero, ← g.hm_xi, hm_comp, hm_sub, AddMonoidHom.sub_apply, e, sub_self, map_zero]

end Generator

universe v
/-- A map into cohomology presented by a roof. -/
structure Roof (l : ℕ) (A : CxSh S) (C : CxSh.{_,v} S) where
  mid : CxSh.{_,v} S
  hmid : Good l mid
  right : Good l C
  map : A.Hom mid
  den : C.Hom mid
  qiso : den.Qiso

namespace Roof

variable (r : Roof l A C)

def send (U : Sh S) (i : ℤ) : h U A i →+ h U C i :=
  (AddEquiv.ofBijective _ (hm_bij r.qiso)).symm.toAddMonoidHom.comp (hm U r.map i)

lemma den_send (x : h U A i) :
    hm U r.den i (r.send U i x) = hm U r.map i x :=
  (AddEquiv.ofBijective _ (hm_bij r.qiso)).apply_symm_apply _

lemma compatible (s : Roof l B D)
    (f : A.Hom B) (m : r.mid.Hom s.mid) (p : C.Hom D)
    (ef : s.map.comp f = m.comp r.map)
    (ep : s.den.comp p = m.comp r.den)
    (x : h U A i) :
    s.send U i (hm U f i x) = hm U p i (r.send U i x) := by
  apply (hm_bij s.qiso).1
  rw [den_send, ← hm_comp, ef, ← hm_comp, ep, hm_comp, hm_comp, den_send]

end Roof

lemma hm_aug (U : Sh S) (f : A.Hom B) (x : h U A i) :
    hm U f.god i (hm U A.augment i x) = hm U B.augment i (hm U f i x) := by
  rw [← hm_comp, ← hm_comp, Hom.augment]

/-- A cohomological operation out of a free generator is determined by its
value on the tautological class. -/
lemma Generator.yoneda (g : Generator l U A i) (r : Roof l A C)
    (hD : Good l D) (p : C.Hom D) (q : A.Hom D)
    (e : hm U p i (r.send U i g.xi) = hm U q i g.xi)
    (V : Sh S) (x : h V A j) :
    hm V p j (r.send V j x) = hm V q j x := by
  obtain ⟨f, hf⟩ := g.yoneda_surj r.right (hm U C.augment i (r.send U i g.xi))
  have H : hm V f j x = hm V C.augment j (r.send V j x) := by
    apply (hm_bij (Hom.Qiso.god r.qiso)).1
    rw [hm_aug, Roof.den_send, ← hm_comp, ← hm_comp]
    refine g.yoneda_hom r.hmid.god ?_ V x
    rw [hm_comp, hm_comp, hf, hm_aug, Roof.den_send]
  apply (hm_bij (D.augment_qiso hD.bdd)).1
  rw [← hm_aug, ← H, ← hm_comp, ← hm_comp]
  refine g.yoneda_hom hD.god ?_ V x
  rw [hm_comp, hf, hm_aug, e, hm_comp]

lemma Generator.yoneda_iso (g : Generator l U A i) (r : Roof l A C)
    (p : C.Hom D) (d : Generator l U D i)
    (e : hm U p i (r.send U i g.xi) = d.xi)
    (V : Sh S) (j : ℤ) :
    Bijective ((hm V p j).comp (r.send V j)) := by
  obtain ⟨f, hf⟩ := g.represent d.good.kill d.x d.cycle
  obtain ⟨q, hq⟩ := d.represent g.good.kill g.x g.cycle
  have a : q.comp f = Hom.id _ := by
    apply g.ext
    change (q.onSection U).f _ ((f.onSection U).f _ g.x) = _
    rw [hf, hq]; rfl
  have b : f.comp q = Hom.id _ := by
    apply d.ext
    change (f.onSection U).f _ ((q.onSection U).f _ d.x) = _
    rw [hq, hf]; rfl
  rw [show (hm V p j).comp (r.send V j) = hm V f j from AddMonoidHom.ext
    (g.yoneda r d.good p f (by rw [e, g.hm_xi, hf]; rfl) V)]
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨hm V q j, fun x => ?_, fun x => ?_⟩
  · rw [← hm_comp, a, hm, Hom.onCochains_id, Cx.Hom.id_H]; rfl
  · rw [← hm_comp, b, hm, Hom.onCochains_id, Cx.Hom.id_H]; rfl

variable {n : ℤ}

def hShift (U : Sh S) (A : CxSh S) (e : i+n=j) :
    h U (A.shift n) i ≃+ h U A j :=
  (AddEquiv.ofBijective ((A.cochainsShift n U).H i)
    (Cx.Hom.qiso_of_bijective _ (A.cochainsShift_bijective n U) i)).trans (Cx.shift.HEquiv _ e)

lemma hShift_hm (f : A.Hom B) (e : i+n=j) (x : h U (A.shift n) i) :
    hShift U B e (hm U (f.shift n) i x) = hm U f j (hShift U A e x) := by
  simp only [hm, hShift, AddEquiv.trans_apply, AddEquiv.ofBijective_apply]
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, Hom.cochainsShift]
  simp

def Generator.shift (g : Generator l U A j) (e : i+n=j) : Generator l U (A.shift n) i where
  x := (A.sectionCx U).reindex e.symm g.x
  sub := g.sub
  basis p u := by subst j; exact g.basis p u
  zero p {k} hk := g.zero p (j := k+n) (fun hh => hk ⟨by omega, hh.2⟩)

lemma Generator.eval_shift (g : Generator l U A j) (e : i+n=j) (p) (u : U p) :
    ((A.shift n).sectionEval U p u).f i (g.shift e).x =
      Cx.shift.mk e ((A.sectionEval U p u).f j g.x) := by subst j; rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD
