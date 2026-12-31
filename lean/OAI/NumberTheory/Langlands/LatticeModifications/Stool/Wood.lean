module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stool
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Still
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.TrajWindow
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Shares

/-!
# Carving the stools

Right label drift is all encoded in windows (chart lemma `notch`).
Writable ink lets us prescribe a left label since it has dense image,
using a single window at the end to get the label literally. In a
twin setup use Shares.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stool

open Langlands

open Langlands.MGL Tori FieldSetup _root_.Filter _root_.Topology _root_.NumberField

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p q : Nat.Primes}
  {l : S.Scope p} {m : S.Scope q}

private def atLabel (x : S.Ink) (j : l.J) (v : l.geometry.V) : Stool l :=
  ⟨x,(1,j⁻¹,v⁻¹),rfl⟩

variable (z : S.Timbre p) {r : ℝ} (R : ℝ) (A : Stave S.aux ℤ)
  (n : l.Nest) (h : n.Ready)

/-- Turn a small left mismatch into remarking. -/
private lemma small (hr : 0 < r) :
    ∀ᶠ j in 𝓝 (1 : l.J), ∀ x v y, TagSynch r z y →
      (atLabel x j v).Low n h A y R := by
  filter_upwards [(n.cue z).still ((n.pose h z A (toAuto 1)).string false) hr R]
    with j hj x v y e
  change Tags.String.Synch R _
    ((n.cue y).shift j⁻¹⁻¹ ((n.pose h y A (toAuto x)).string false))
  rw [inv_inv]
  exact hj y e.symm _ (n.synch h A _ _ false e)



variable [HaveLocale]

private lemma label_atLabel {d x} {j : l.J} {v g}
    (e : toAuto x = l.view d (g,j,v)) :
    (atLabel x j v).label = (Offset.adel g)⁻¹ • d := by
  change l.view (toAuto x) (1,j⁻¹,v⁻¹) = _
  rw [e,← l.view_mul]
  simpa using l.viewArch d g

private lemma exact_atLabel {d x} {j : l.J} {v}
    (e : toAuto x = l.view d (1,j,v)) :
    (atLabel x j v).label = d := by
  simp [label_atLabel e]

omit [HaveLocale] in
private lemma dense [Fit] (d : S.Dot) {U} (hd : U ∈ 𝓝 d) :
    ∃ h, S.Writable ∅ h ∧ toAuto h ∈ U := by
  let v : InfinitePlace F := Classical.arbitrary _
  obtain ⟨x,rfl⟩ := toAuto_surjective d
  obtain ⟨_,hx,_,⟨γ,rfl⟩,g,hg,rfl⟩ :=
    mem_closure_iff_nhds.mp (Fit.dense _ (Set.singleton_nonempty v.toPlace) x) (toAuto ⁻¹' U)
      (continuous_toAuto.tendsto _ hd)
  change toAuto (rat γ * g) ∈ U at hx
  rw [toAuto_rat_mul] at hx
  refine ⟨g,fun w _ => hg w.toPlace ?_,hx⟩
  simp


private lemma image (l : S.Scope p) (d : S.Dot) {W} (h : W ∈ 𝓝 (1 : l.Window)) :
    l.view d '' W ∈ 𝓝 d := by
  let := l.action
  have a : l.view d '' W ∈ 𝓝 (l.view d 1) :=
    (l.geometry_OK.openMap d).image_mem_nhds h
  rwa [l.view_one] at a

theorem carve [Fit] (d : S.Dot) (hr : 0 < r) :
    ∃ s : Stool l, s.Carved ∧ s.label = d ∧
      ∀ y, TagSynch r z y → s.Low n h A y R := by
  let := l.action
  have hm : ∀ᶠ w in 𝓝 (1 : l.Window), ∀ x y, TagSynch r z y →
      (atLabel x w.2.1 w.2.2).Low n h A y R := by
    have ht : Tendsto (fun w : l.Window => w.2.1) (𝓝 1) (𝓝 1) :=
      continuous_snd.fst.tendsto _
    exact (ht.eventually (small z R A n h hr)).mono fun _ hw x => hw x _
  obtain ⟨x,hx,⟨g,j,v⟩,h,e⟩ := dense d (image l d hm)
  exact ⟨atLabel (x * Offset.adel g⁻¹) j v,hx.offset _,exact_atLabel (by
    rw [toAuto_mul,← e,← l.viewArch,← l.view_mul]; simp),h _⟩

variable {I : Type} {U : UFrame I}

private theorem notch (l : S.Scope p) (d : S.Dot) {X : I → S.Dot}
    (t : Tendsto X U.f (𝓝 d)) :
    ∃ w : I → l.Window, Tendsto w U.f (𝓝 1) ∧ ∀ᶠ i in U.f, X i = l.view d (w i) := by
  let := l.action
  obtain ⟨W,hW,inj⟩ := l.geometry_OK.chart d
  have a : ∀ᶠ i in U.f, ∃ w ∈ W, l.view d w = X i :=
    t (image l d hW)
  obtain ⟨w,hw⟩ := U.eventually_exists.mp a
  refine ⟨w,fun Z hZ => ?_,hw.mono fun _ h => h.2.symm⟩
  have b : ∀ᶠ i in U.f, ∃ w ∈ W ∩ Z, l.view d w = X i :=
    t (image l d (inter_mem hW hZ))
  change ∀ᶠ i in U.f, w i ∈ Z
  filter_upwards [b,hw] with i hi h
  obtain ⟨x,⟨hx,g⟩,e⟩ := hi
  exact (inj hx h.1 (e.trans h.2.symm)) ▸ g


theorem pair {J : Type} {ban} {M : S.Maple J}
    {a : l.Rigging J I} {b : m.Rigging J I}
    (e : M.Shares ban U.f b a)
    (d : S.Dot) (z : S.Timbre p) (z' : S.Timbre q) (R : ℝ)
    (A A' : Stave S.aux ℤ) (h : a.nest.Ready) (h' : b.nest.Ready) (hr : 0 < r) :
    ∃ (d' : S.Dot) (δ : I → Offset S.n F) (s : I → Stool l) (s' : I → Stool m)
        (x : I → S.Ink),
      Tendsto δ U.f (𝓝 1) ∧ ∀ᶠ i in U.f,
        (S.Writable ban (x i) ∧
          (s i).ink = diag (a.multiplier M i) * x i ∧
          (s' i).ink = diag (b.multiplier M i) * x i) ∧
        (s i).label = d ∧ (s' i).label = (Offset.adel (δ i))⁻¹ • d' ∧
        (∀ y, TagSynch r z y → (s i).Low _ h A y R) ∧
        ∀ y, TagSynch r z' y → (s' i).Low _ h' A' y R := by
  obtain ⟨K,hK,ev⟩ := e {d} isCompact_singleton
  have ev' : ∀ᶠ i in U.f, ∃ (x : S.Ink) (s : Stool l),
      S.Writable ban x ∧ s.ink = diag (a.multiplier M i) * x ∧
      b.label M i x ∈ K ∧ s.label = d ∧ ∀ y, TagSynch r z y → s.Low _ h A y R := by
    filter_upwards [ev] with i hi
    obtain ⟨x,u,k,j,hj,v,e⟩ := hi d rfl _ (small z R A a.nest h hr)
    exact ⟨x,atLabel _ j v,u,rfl,k,exact_atLabel e,hj _ v⟩
  obtain ⟨x,g⟩ := U.eventually_exists.mp ev'
  have : Nonempty (Stool l) := ⟨⟨1,1,rfl⟩⟩
  obtain ⟨s,g⟩ := U.eventually_exists.mp g
  let Y (i : I) : S.Ink := diag (b.multiplier M i) * x i
  obtain ⟨d',-,t⟩ := hK.ultrafilter_le_nhds (U.ultra.map (fun i => toAuto (Y i)))
    (le_principal_iff.mpr (show ∀ᶠ i in U.f, b.label M i (x i) ∈ K from
      g.mono fun _ h => h.2.2.1))
  obtain ⟨w,t,e⟩ := notch (U := U) m d' (X := fun i => toAuto (Y i)) t
  refine ⟨d',_,s,fun i => atLabel (Y i) (w i).2.1 (w i).2.2,x,(continuous_fst.tendsto _).comp t,?_⟩
  have ts : Tendsto (fun i => (w i).2.1) U.f (𝓝 1) := (continuous_snd.fst.tendsto _).comp t
  filter_upwards [g,e,ts.eventually (small z' R A' b.nest h' hr)] with i hi ei si
  exact ⟨⟨hi.1,hi.2.1,rfl⟩,hi.2.2.2.1,label_atLabel ei,hi.2.2.2.2,si _ _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stool
