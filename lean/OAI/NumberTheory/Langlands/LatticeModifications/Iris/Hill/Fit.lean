module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Orbit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Coasts
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Adjusting sites: close hits preserve boundedness
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill

open Wall Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {h : Hill l}

variable {Ω : Cell S}

lemma Hit.bounded {t} (ht : 0 < t) (hw : h.w.Native)
    {x y : h.Site} (hh : h.Hit Ω t (x,y)) (a : ℤ) :
    (x.string false).Bounded a ↔ (y.string false).Bounded a := by
  refine ((hh.2 ()).lat (Fin.last _)).bounded_iff ?_
  exact mul_pos ht ((hw ()).pos _)

variable [HaveLocale]

lemma Hit.level (Ω : Cell S) (n : ℕ) :
    ∃ m : ℕ, ∀ {x y : h.Site} {t}, x.Tier n → h.Hit Ω t (x,y) → y.label ∈ S.levels m := by
  let := l.action
  have hc := ((S.levels.isCompact n).prod Ω.isJordan.compact).image l.geometry_OK.continuous_shift
  obtain ⟨m,hm⟩ := S.levels.exists_superset_of_isCompact hc
  refine ⟨m,fun {x y _} hx ⟨⟨g,hg,e⟩,_⟩ => ?_⟩
  exact hm ⟨(x.label,g),⟨hx.label,subset_closure hg⟩,e.symm⟩

lemma window_one (y : h.Site) : y.window 1 = y := by
  simp [FieldSetup.Scope.Quake.Pair.window]

/-- Beats whenever failures admit an adjustment at the second site
making contact with the first site while giving the desired fee.
There is no need to impose a separate uniformity hypothesis on the adjustment. -/
lemma beats_adjust (Ω : Cell S) {t : ℝ} (hw : h.w.Native) (ht : 0 < t)
    {f g : Fee (h.Site × h.Site)}
    (adjust : ∀ x y, f (x,y) < g (x,y) →
      ∃ j v, h.Hit Ω t (x,y.window (1,j,v)) ∧
        g (x,y) ≤ f (x,y.window (1,j,v))) :
    h.Beats f g := by
  intro n
  obtain ⟨m,hm⟩ := Hit.level (h := h) Ω n
  obtain ⟨K,hK,useK⟩ := l.shifts_compact n n
  let N := n+(n+n)+m
  have le : n ≤ N := by dsimp [N]; omega
  have le' : m ≤ N := by dsimp [N]; omega
  refine ⟨N,insert 1 (Inv.inv '' K), (hK.image continuous_inv).insert 1, ?_⟩
  intro x y hx hy
  rcases le_or_gt (g (x,y)) (f (x,y)) with e|e
  · refine ⟨1,Set.mem_insert .., 1, ?_⟩
    change (y.window 1).Tier N ∧ _ ≤ f (x, y.window 1)
    rw [window_one]
    exact ⟨hy.mono le,e⟩
  obtain ⟨j,v,hh,c⟩ := adjust x y e
  have bnd : (h.q.shift j⁻¹ (y.string false)).Bounded n :=
    (hh.bounded ht hw _).mp (hx.bound _)
  have hj := l.bounded_shift (hy.bound _) bnd
  refine ⟨j, Or.inr ⟨_,useK (hy.bound _) bnd,inv_inv _⟩, v, ⟨?_,?_⟩,c⟩
  · exact S.levels.subset le' (hm hx hh)
  · intro s
    exact (l.shift_bounded hj (hy.bound s)).weaken (by dsimp [N]; omega)

open MulOpposite

omit [HaveLocale] in
private theorem adjuster {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
    [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
    [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H] [Group H]
    {G : Plaque.Geo J D H} (ok : G.OK)
    {d e : D} {i j k : J} {g : H}
    (hb : G.Blur (op k • G.shift (op i • d) g) (op j • e)) :
    ∃ v, G.view e (1,(i*k*j⁻¹)⁻¹,v) = G.shift d g := by
  obtain ⟨v,hv⟩ := ok.blur_equivalence.symm hb
  rw [ok.blur_smul, ok.shift_smul, ← mul_smul, ← op_mul] at hv
  refine ⟨v,?_⟩
  rw [mul_inv_rev, inv_inv]
  unfold Plaque.Geo.view
  dsimp only
  rw [ok.shift_one,ok.blur_smul,op_mul,mul_smul,hv,op_inv,inv_smul_smul]

omit [HaveLocale] in
def turn (h : Hill l) (j : (l.roster Unit).JAll) (x : h.Site) : h.scene.Strings :=
  h.scene.spinSMul.smul j (h.strings x)

omit [HaveLocale] in
lemma window_strings (y : h.Site) (j : (l.roster Unit).JAll) (v) :
    h.strings (y.window (1,(j ())⁻¹,v)) = h.turn j y := by
  funext u
  change h.q.shift ((j ())⁻¹)⁻¹ _ = _
  rw [inv_inv]
  rfl

omit [HaveLocale] in
def Sees (h : Hill l) (z : h.shape.Coast) (t : ℝ) (i : (l.roster Unit).JAll)
    (x : h.Site) : Prop :=
  Scene.CrossNear (t • h.w) (h.turn i⁻¹ x) (z.radio l.field)

omit [HaveLocale] in
def act (i : (l.roster Unit).JAll) (d : (l.setting Unit).D) :=
  (l.setting Unit).action.smul (op i) d

lemma hit_adjust {z : h.shape.Coast} {t : ℝ} {x y : h.Site}
    {i j k : (l.roster Unit).JAll}
    (hx : h.Sees z t i x)
    (hy : h.Sees z t j y)
    (hk : k ∈ z.stab)
    {g : Unit → Offset S.n F} (hg : g () ∈ Ω)
    (hb : let G := l.geometry.pi Unit
          G.Blur (act k (G.shift (act i (h.label x)) g)) (act j (h.label y))) :
    ∃ a v, h.Hit Ω t (x, y.window (1,a,v)) := by
  let := l.action
  obtain ⟨b,hb⟩ := hb
  obtain ⟨v,hv⟩ := adjuster l.geometry_OK (d := x.label) (e := y.label) (i := i ()) (j := j ())
    (k := k ()) (g := g ()) ⟨b (), congrFun hb ()⟩
  refine ⟨((i*k*j⁻¹) ())⁻¹, v, ⟨_,hg,hv⟩, ?_⟩
  rw [window_strings]
  exact z.align hx hy hk

lemma Hit.follow {z : h.shape.Coast} {t : ℝ} {x y : h.Site}
    (hh : h.Hit Ω t (x,y)) {i : (l.roster Unit).JAll}
    (hx : h.Sees z t i x) :
    h.Sees z t i y ∧
    (∃ g : Unit → Offset S.n F, g () ∈ Ω ∧
       (l.geometry.pi Unit).shift (act i (h.label x)) g = act i (h.label y)) := by
  obtain ⟨⟨g,hg,e⟩,near⟩ := hh
  refine ⟨(near.symm.crossNear.gauged i⁻¹).trans hx, fun _ => g,hg,?_⟩
  let := l.action
  funext u
  change l.geometry.shift (op (i u) • x.label) g = op (i u) • y.label
  have e : y.label = l.geometry.shift x.label g := e
  rw [l.geometry_OK.shift_smul,e]

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill
