module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Ignition
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.High
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Glue

/-!
# Prescription localization

Independence of positive criterion on subdividing an actual family. Method
supplement, not needed to compute Trace (the price argument applies at every
presentation anyway). Conditions are local on plaques.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union

open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT Oriel _root_.CategoryTheory

set_option autoImplicit false

section
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {ι κ : Type}

/-- First family has smaller fees locally: its support is smaller, and
on overlap (restrict a first plaque, with its own framing, to lie over
the land of a second plaque) it asks at most that second plaque's fee. -/
structure LocalLE (m : ι → Pantry g) (v : ι → S.FanMap)
    (m' : κ → Pantry g) (v' : κ → S.FanMap) : Prop where
  support i : (v i).land ⊆ ⋃ k, (v' k).land
  toll i k (u : S.FanMap) : u.Sub (v i) → u.land ⊆ (v' k).land →
    ∀ z, 0 < z → (m i).L.toll u z ≤ (m' k).L.toll (v' k) z

variable {m : ι → Pantry g} {v : ι → S.FanMap}
  {m' : κ → Pantry g} {v' : κ → S.FanMap}

/-- For instance, same local prescription and framing on every overlap. -/
lemma LocalLE.of_agree (supp : ∀ i, (v i).land ⊆ ⋃ k, (v' k).land)
    (same : ∀ i k x, x ∈ (v i).front → x ∈ (v' k).land →
      x ∈ (v' k).front ∧ (m i).L.W = (m' k).L.W) :
    LocalLE m v m' v' where
  support := supp
  toll i k u sub land z _ := by
    let := (l.setting Unit).action
    intro b
    apply lens_le_iff.mpr
    refine ⟨lens_nonneg, ?_⟩
    rintro d hd dz j ⟨x,hx,e⟩ ball
    obtain ⟨mem,eq⟩ := same i k x (sub hx) (land (u.front_subset hx))
    exact le_lens hd dz j ⟨x,mem,e⟩ (eq ▸ ball)

/-- Glue a property across a disjoint cover of land. -/
private theorem patch (l : S.Scope p) [HaveLocale] {v : S.FanMap}
    {P : S.FanMap → Prop} (emp : ∀ u : S.FanMap, u.land = ∅ → P u)
    (glue : ∀ {a b u}, Moray.Split l a b u → P a → P b → P u)
    (disj : Pairwise fun i j => Disjoint (v' i).land (v' j).land)
    (part : ∀ (a : S.FanMap), a.Sub v → ∀ k, a.land ⊆ (v' k).land → P a) :
    ∀ s : Finset κ, ∀ u : S.FanMap, u.Sub v → u.land ⊆ ⋃ k ∈ s, (v' k).land → P u := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u _ h
    exact emp u (by simpa using h)
  | @insert k s hk ih =>
    intro u sub cov
    obtain ⟨t,-,ht⟩ := FieldSetup.FanMap.glue (fun i : s => v' i)
      (fun _ _ h => disj (Subtype.val_injective.ne h))
    have dj : Disjoint (v' k).land t.land := by
      rw [ht, Set.disjoint_iUnion_right]
      exact fun i => disj (fun e => hk (e.symm ▸ i.property))
    rw [Set.iUnion_subtype] at ht
    rw [Finset.set_biUnion_insert, ← ht] at cov
    obtain ⟨a, sa, ea⟩ := u.cut l ((v' k).land_unram l)
    obtain ⟨b, sb, eb⟩ := u.cut l (t.land_unram l)
    have pa : P a := part a (Set.Subset.trans sa sub) k (ea.symm ▸ Set.inter_subset_right)
    have pb : P b := ih b (Set.Subset.trans sb sub)
      (by rw [eb, ← ht]; exact Set.inter_subset_right)
    refine glue ⟨sa, sb, (a.coin_disjoint_iff l b).mpr ?_,
      ((u.coin_union_iff l a b).mpr ?_).symm⟩ pa pb
    · rw [ea, eb]
      exact dj.mono Set.inter_subset_right Set.inter_subset_right
    · rw [ea, eb, ← Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_left cov]
end

namespace Foyer.Brace

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}
  [Serre.Available.{0}] [HaveLocale]
  {κ : Type} [Fintype ι] [Fintype κ]
  {s : Foyer P I} {D : Daylight S} {r : Reservoir} {c : Census}
  {K K' : Set S.clock.Color} {j : ℕ} {g : Rise P.l Unit} {bare bare' : Pantry g}
  {m : ι → Pantry g} {m' : κ → Pantry g} {v : ι → S.FanMap} {v' : κ → S.FanMap}
  {o : ι → Ribbon P.out S} {o' : κ → Ribbon P.out S}
  (h : s.Brace D r K j bare m v o) (h' : s.Brace D r K' j bare' m' v' o')
  (ig : Ignition D r c s.wa) {y : ℚ}
include h h' ig

theorem fee_antitone (hy : 0 ≤ y) (le : LocalLE m v m' v') :
    Below s.station
      (meet .univ (fun k => s.badge (o' k) y))
      (meet .univ (fun i => s.badge (o i) y)) := by
  have watch : Watch s.wa P.t s.G P.face s.deck s.m s.width :=
    ⟨⟨h.act.sub, h.viable.fits, h.act.under, h.act.covers⟩, h.act.wide, h.act.ok⟩
  refine Blo.le_meet fun i _ => ?_
  let B := meet Finset.univ (fun k => s.badge (o' k) y)
  obtain ⟨_,ha⟩ := Set.nonempty_Ioo.mpr ((m i).rate_pos D K)
  let T (u : S.FanMap) : Prop := ∀ b : Ribbon P.out S,
    (m i).Clear D r K P.t s.G j u b → Below s.station B (s.badge b y)
  suffices t : T (v i) from t _ (h.clear i)
  have dj : Pairwise fun i k => Disjoint (v' i).land (v' k).land :=
    fun _ _ ne => ((v' _).coin_disjoint_iff P.l _).mp (h'.disjoint ne)
  refine patch P.l (P := T) (v := v i) ?_ ?_ dj ?_ Finset.univ _ (fun _ => id)
    (by simpa using le.support i)
  · -- empty plaque: spans with itself
    intro u eu b c
    have sp : Moray.Split P.l u u u :=
      ⟨fun _ => id, fun _ => id, (u.coin_disjoint_iff P.l u).mpr (by simp [eu]),
        Set.union_self _⟩
    refine Blo.top.trans <| Below.trans ?_ (Blo.sup_le Blo.refl Blo.refl)
    filter_upwards [upper_live h.act.ne ha.1 hy] with x hx
    exact (c.cloven c c ig watch sp ha hx).sup
  · -- glue: use split law
    intro a p _ sp ta tp b c
    obtain ⟨ba, ca⟩ := c.toGate.serve ig.fuel a
    obtain ⟨bp, cp⟩ := c.toGate.serve ig.fuel p
    refine (Blo.le_inf (ta ba ca) (tp bp cp)).trans ?_
    filter_upwards [upper_live h.act.ne ha.1 hy] with x hx
    exact (c.cloven ca cp ig watch sp ha hx).inf_le
  · -- local comparison
    intro a sub k land b c
    refine Below.trans (Blo.meet_le (Finset.mem_univ k)) ?_
    filter_upwards [upper_live h.act.ne ((m i).rate_pos D K) hy,
      upper_live h.act.ne ((m' k).rate_pos D K') hy] with x hx hx'
    exact c.quoin (h'.clear k) ig watch (le.toll i k a sub land) hx hx'

variable (rep : Republic W D r)
include rep

lemma slit_antitone (hy : 0 ≤ y) (le : LocalLE m v m' v') {t} (ht : t ∈ Set.Ico 0 s.H) :
    Below s.station (s.slit (Finset.univ.sup o') y t) (s.slit (Finset.univ.sup o) y t) := by
  have p := (rep.quest h).toPin
  have p' := (rep.quest h').toPin
  have mid := (p'.joint_badge hy Finset.univ).1.trans <|
    (h.fee_antitone h' ig hy le).trans (p.joint_badge hy _).2
  exact (p'.slit_knot (p'.joint_visible hy _) ht).1.trans <|
    (Blo.inf_mono mid Blo.refl).trans (p.slit_knot (p.joint_visible hy _) ht).2

/-- Positive record criterion insensitive to subdivision. -/
theorem reprice (le : LocalLE m v m' v') (ge : LocalLE m' v' m v)
    (hy : 0 ≤ y) {d} (hd : d ∈ Set.Ioc 0 s.H)
    {mode w X} (f : X ⟶ s.ord mode w) :
    s.Rune (Finset.univ.sup o) mode w y d f ↔
      s.Rune (Finset.univ.sup o') mode w y d f := by
  have a := (rep.quest h).active mode w
  have g := h.slit_antitone h' ig rep hy le (depth_mem hd)
  have g' := h'.slit_antitone h ig rep hy ge (depth_mem hd)
  exact ⟨fun h => a.twin h ⟨g',g⟩, fun h => a.twin h ⟨g,g'⟩⟩

end Foyer.Brace
end OAI.NumberTheory.Langlands.LatticeModifications.Union
