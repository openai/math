module

public import OAI.NumberTheory.Langlands.Hyper.Construct
public import OAI.NumberTheory.Langlands.Hyper.H

/-!
# Acyclic targets and homotopies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  {U V W : Coeff k C} {m n : ℤ}

/-- Locally acyclic. -/
def Acyclic (J : GrothendieckTopology C) (V : Coeff k C) : Prop :=
  ∀ ⦃X⦄ (x : V.obj X), (V.dg X).d x = 0 →
    Loc J fun Y f => ∃ y, (V.dg Y).d y = V.res f x

namespace Acyclic

abbrev extend (h : Acyclic J V) (R : Res J L) : Res J L where
  toCoeff := R.toCoeff.prod V
  ε := R.ε.pre (R.toCoeff.fst V)
  surj x := (R.surj x).mono (by
    rintro Y _ ⟨y, hy, e⟩
    exact ⟨(y,0), Prod.ext hy (map_zero (V.dg Y).d), e⟩)
  acyclic x dx εx :=
    ((R.acyclic x.1 (congrArg Prod.fst dx) εx).and (h x.2 (congrArg Prod.snd dx))).mono (by
      rintro _ _ ⟨⟨y,hy⟩,⟨z,hz⟩⟩
      exact ⟨(y,z), Prod.ext hy hz⟩)

lemma roof_zero₀ (h : Acyclic J V) (R : Res J L) (f : Cycle R.toCoeff V 0) :
    H.roof R f = 0 := by
  let a (g : Cycle R.toCoeff V 0) : R.Map (h.extend R) :=
    ⟨(Cycle.id _).prod g, fun _ _ => rfl⟩
  have e g : H.roof R g = H.roof (h.extend R) (R.toCoeff.snd V) :=
    H.roof_refine (a g) (R.toCoeff.snd V)
  rw [e f, ← e 0, map_zero]


lemma raise (h : Acyclic J V) (m : ℤ) : Acyclic J (V.raise m) := h

lemma roof_zero (h : Acyclic J V) (R : Res J L) (f : Cycle R.toCoeff V m) :
    H.roof R f = 0 := by
  let g := ((V.up (-m)).comp f).cast (neg_add_cancel m)
  have e : H.post (V.down (-m)) (H.roof R g) = H.roof R f := by
    rw [H.post_roof]
    exact H.roof_congr (by omega) fun _ _ => rfl
  rw [← e, (h.raise _).roof_zero₀, map_zero]

lemma eq_zero (h : Acyclic J V) (x : H J L V) : x = 0 := by
  induction x using H.induction with
  | roof => exact h.roof_zero ..
  | add _ _ hx hy => rw [hx, hy, add_zero]

end Acyclic

namespace Cycle

lemma fiber_id_acyclic : Acyclic J (Cycle.id V).fiber := by
  intro X x hx
  refine .all fun Y u => ?_
  have h : x.1 - (V.dg X).d x.2 = 0 := congrArg Prod.snd hx
  refine ⟨(V.res u x.2,0), Prod.ext ?_ ?_⟩
  · change (V.dg Y).d (V.res u _) = V.res u x.1
    rw [V.d_res, sub_eq_zero.mp h]
  · change _ - (V.dg Y).d 0 = _
    rw [map_zero, sub_zero]; rfl

/-- Nullhomotopic (signless convention). -/
def Null (f : Cycle V W m) : Prop :=
  ∃ h, IsCochain V W (m-1) h ∧
    ∀ X x, f.app X x = (W.dg X).d (h X x) + h X ((V.dg X).d x)

namespace Null

variable {f g : Cycle V W m}

lemma zero : Null (0 : Cycle V W m) := ⟨0, .zero, fun _ _ => by simp⟩

lemma add (hf : f.Null) (hg : g.Null) : (f+g).Null :=
  let ⟨_,hh,eh⟩ := hf
  let ⟨_,hi,ei⟩ := hg
  ⟨_, hh.add hi, fun _ _ => by
    simp only [add_app, Pi.add_apply, LinearMap.add_apply, eh, ei, map_add]
    exact add_add_add_comm ..⟩

lemma smul (hf : f.Null) (r : k) : (r • f).Null :=
  let ⟨_,hh,eh⟩ := hf
  ⟨_, hh.smul r, fun _ _ => by simp [eh, smul_add]⟩

lemma pre (hf : f.Null) (a : Cycle U V 0) : (f.pre a).Null :=
  let ⟨_,hh,eh⟩ := hf
  ⟨_, add_zero (m-1) ▸ hh.comp a.cochain, fun _ _ => by simp [eh, a.comm]⟩

lemma post (hf : f.Null) (a : Cycle W U n) : (a.comp f).Null :=
  let ⟨_,hh,eh⟩ := hf
  ⟨_, (show n + (m-1) = n+m-1 by omega) ▸ a.cochain.comp hh, fun _ _ => by simp [eh, a.comm]⟩

lemma cast (hf : f.Null) (e : m = n) : (f.cast e).Null := by subst n; exact hf

lemma lift {a : Cycle W U 0} (h : (a.comp f).Null) :
    ∃ g : Cycle V a.fiber m, ∀ X x, (g.app X x).1 = f.app X x := by
  obtain ⟨b,hb,eb⟩ := h.cast (zero_add m)
  have hco := a.fiber_cochain f.cochain hb
  refine ⟨⟨_, hco, ?_⟩, fun _ _ => rfl⟩
  intro X x
  refine Prod.ext (f.comm X x) ?_
  change a.app X (f.app X x) - _ = _
  exact sub_eq_iff_eq_add'.mpr (eb X x)

/-- The roof of a nullhomotopic map vanishes. -/
lemma roof_zero {R : Res J L} {f : Cycle R.toCoeff W m} (h : f.Null) : H.roof R f = 0 := by
  obtain ⟨g,hg⟩ := lift (h.post (Cycle.id W))
  have e : H.post (Cycle.id W).fiberFst (H.roof R g) = H.roof R f := by
    rw [H.post_roof]
    exact H.roof_congr (zero_add m) hg
  rw [← e, fiber_id_acyclic.roof_zero R g, map_zero]

end Null

lemma fiber_null (a : Cycle V W 0) : (a.pre a.fiberFst).Null :=
  ⟨_, a.fiber_snd, fun _ _ => (add_sub_cancel _ _).symm⟩

end Cycle

end OAI.NumberTheory.Langlands.Hyper
