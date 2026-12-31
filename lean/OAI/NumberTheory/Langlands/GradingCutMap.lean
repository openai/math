module

public import OAI.NumberTheory.Langlands.CutSeq
public import OAI.NumberTheory.Langlands.RankMonoHom
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Maps on limiting windows

A `CutSeq.Map` is given by microscopic maps that are monotone a.e.
and asymptotically rank preserving, between windows of matching limiting mass.
This structure is useful for replicating diagrams, since it retains actual
representatives before passing to the limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.CutSeq

open Filter (Tendsto)

variable {I : Type*} {U : UFrame I}

section Limit

variable (X : CutSeq U)

/-- Sequences of cuts. -/
abbrev Sec := ∀ i, X.L i

theorem tendsto_rk (x : X.Sec) :
    Tendsto (fun i => rk (x i)) U.f (nhds (rk (X.lim x))) := by
  simpa only [Pi.one_apply, one_mul] using X.lim.tendsto_rk x

theorem tendsto_gap (x y : X.Sec) :
    Tendsto (fun i => gap (x i) (y i)) U.f (nhds (gap (X.lim x) (X.lim y))) := by
  simpa only [Pi.one_apply, one_mul] using X.lim.tendsto_gap x y

theorem tendsto_rdist (x y : X.Sec) :
    Tendsto (fun i => rdist (x i) (y i)) U.f (nhds (rdist (X.lim x) (X.lim y))) := by
  simpa only [Pi.one_apply, one_mul] using X.lim.tendsto_rdist x y

theorem lim_le_of_error {x y : X.Sec} {ε : I → ℝ}
    (hε : Tendsto ε U.f (nhds 0))
    (h : ∀ᶠ i in U.f, gap (x i) (y i) ≤ ε i) :
    X.lim x ≤ X.lim y :=
  gap_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto (X.tendsto_gap x y) hε h) (gap_nonneg ..))

theorem lim_eq_of_error {x y : X.Sec} {ε : I → ℝ}
    (hε : Tendsto ε U.f (nhds 0))
    (h : ∀ᶠ i in U.f, rdist (x i) (y i) ≤ ε i) :
    X.lim x = X.lim y :=
  rdist_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto (X.tendsto_rdist x y) hε h) (rdist_nonneg ..))

/-- Limiting mass. -/
def mass : ℝ := rk (⊤ : X.lat)

theorem tendsto_mass :
    Tendsto (fun i => rk (⊤ : X.L i)) U.f (nhds X.mass) := by
  simpa only [map_top] using! X.tendsto_rk ⊤

/-- Choose representatives. -/
def repr (x : X.lat) : X.Sec := (X.lim_surjective x).choose

@[simp] theorem lim_repr (x : X.lat) : X.lim (X.repr x) = x := (X.lim_surjective x).choose_spec

end Limit

/-- Maps preserving rank at the limit. -/
structure Map (X Y : CutSeq U) where
  micro (i : I) : X.L i → Y.L i
  mono : ∀ᶠ i in U.f, Monotone (micro i)
  rk_eq (x : X.Sec) : rk (Y.lim fun i => micro i (x i)) = rk (X.lim x)
  mass_eq : X.mass = Y.mass

namespace Map

variable {X Y Z : CutSeq U} (f : Map X Y)

/-- Act on representatives. -/
def send (x : X.Sec) : Y.Sec := fun i => f.micro i (x i)

theorem rk_lim_send (x : X.Sec) :
    rk (Y.lim (f.send x)) = rk (X.lim x) := f.rk_eq x

theorem respects {x y : X.Sec} (h : X.lim x ≤ X.lim y) :
    Y.lim (f.send x) ≤ Y.lim (f.send y) := by
  have h₁ : Y.lim (f.send (x ⊓ y)) ≤ Y.lim (f.send x) :=
    Y.lim.mono (f.mono.mono fun _ hi => hi inf_le_left)
  have he : Y.lim (f.send (x ⊓ y)) = Y.lim (f.send x) := by
    apply eq_of_le_of_rk_ge h₁
    rw [rk_lim_send, rk_lim_send, map_inf, inf_eq_left.mpr h]
  rw [← he]
  exact Y.lim.mono (f.mono.mono fun _ hi => hi inf_le_right)

/-- Limiting monotone map. -/
def map : RankMono X.lat Y.lat where
  toFun x := Y.lim (f.send (X.repr x))
  monotone _ _ h := f.respects (by rwa [lim_repr, lim_repr])
  map_top := by
    apply eq_of_le_of_rk_ge le_top
    rw [rk_lim_send, X.lim_repr]
    exact f.mass_eq.ge
  map_bot := by
    symm
    apply eq_of_le_of_rk_ge bot_le
    rw [rk_lim_send, X.lim_repr, rk_bot, rk_bot]
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply _ := by rw [rk_lim_send, X.lim_repr, one_mul]

@[simp] theorem map_scale : f.map.scale = 1 := rfl

theorem rk_map (x : X.lat) : rk (f.map x) = rk x := by simp

theorem map_lim (x : X.Sec) :
    f.map (X.lim x) = Y.lim (f.send x) :=
  le_antisymm (f.respects (X.lim_repr _).le) (f.respects (X.lim_repr _).ge)

theorem map_lim_of_eq {x : X.Sec} {y : Y.Sec}
    (h : ∀ᶠ i in U.f, f.micro i (x i) = y i) :
    f.map (X.lim x) = Y.lim y :=
  (f.map_lim x).trans (Y.lim.congr h)

theorem map_lim_approx {x : X.Sec} {y : Y.Sec} {ε : I → ℝ}
    (hε : Tendsto ε U.f (nhds 0))
    (h : ∀ᶠ i in U.f, rdist (f.micro i (x i)) (y i) ≤ ε i) :
    f.map (X.lim x) = Y.lim y :=
  (f.map_lim x).trans (Y.lim_eq_of_error hε h)

/-- When the limiting map is a lattice homomorphism. -/
def IsHom : Prop := ∀ x y, f.map (x ⊔ y) = f.map x ⊔ f.map y

/-- Limiting lattice homomorphism. -/
def hom (h : f.IsHom) : RankHom X.lat Y.lat :=
  f.map.toRankHom h

@[simp] theorem hom_apply (h : f.IsHom) (x : X.lat) : f.hom h x = f.map x := rfl

@[simp] theorem hom_scale (h : f.IsHom) : (f.hom h).scale = 1 := rfl

theorem isHom_of_sup (h : ∀ᶠ i in U.f, ∀ x y, f.micro i (x ⊔ y) = f.micro i x ⊔ f.micro i y) :
    f.IsHom := by
  intro x y
  obtain ⟨x, rfl⟩ := X.lim_surjective x
  obtain ⟨y, rfl⟩ := X.lim_surjective y
  rw [← map_sup, f.map_lim, f.map_lim, f.map_lim, ← map_sup]
  exact Y.lim.congr (h.mono fun _ hi => hi _ _)

/-- Compose. -/
def comp (g : Map Y Z) (f : Map X Y) : Map X Z where
  micro i := g.micro i ∘ f.micro i
  mono := (g.mono.and f.mono).mono (fun _ hi => hi.1.comp hi.2)
  rk_eq x := (g.rk_lim_send (f.send x)).trans (f.rk_lim_send x)
  mass_eq := f.mass_eq.trans g.mass_eq

@[simp] theorem comp_map (g : Map Y Z) (x : X.lat) :
    (g.comp f).map x = g.map (f.map x) := by
  obtain ⟨x, rfl⟩ := X.lim_surjective x
  rw [map_lim, map_lim, map_lim]
  rfl

theorem IsHom.comp {g : Map Y Z} {f : Map X Y} (hg : g.IsHom) (hf : f.IsHom) :
    (g.comp f).IsHom := by
  intro x y
  rw [comp_map, hf, hg, comp_map, comp_map]

theorem eq_of_map_le (g : Map X Y) {x : X.lat}
    (h : f.map x ≤ g.map x) : f.map x = g.map x := by
  apply eq_of_le_of_rk_ge h
  rw [rk_map, rk_map]

theorem map_eq_of_le (g : Map X Y)
    (h : ∀ᶠ i in U.f, ∀ x, f.micro i x ≤ g.micro i x) (x : X.lat) :
    f.map x = g.map x := by
  obtain ⟨x, rfl⟩ := X.lim_surjective x
  apply eq_of_map_le
  rw [map_lim, map_lim]
  exact Y.lim.mono (h.mono fun _ hi => hi _)

theorem tendsto_sub (x : X.Sec) :
    Tendsto (fun i => rk (f.micro i (x i)) - rk (x i)) U.f (nhds 0) := by
  simpa only [f.rk_lim_send, sub_self] using!
    (Y.tendsto_rk (f.send x)).sub (X.tendsto_rk x)

theorem rk_lims_eq_of_sub {x : X.Sec} {y : Y.Sec}
    (h : Tendsto (fun i => rk (y i) - rk (x i)) U.f (nhds 0)) :
    rk (Y.lim y) = rk (X.lim x) :=
  sub_eq_zero.mp (tendsto_nhds_unique ((Y.tendsto_rk y).sub (X.tendsto_rk x)) h)

/-- Lift maps already rank-preserving. -/
def ofExact (k : ∀ i, X.L i → Y.L i)
    (hm : ∀ᶠ i in U.f, Monotone (k i))
    (hr : ∀ᶠ i in U.f, ∀ x, rk (k i x) = rk x)
    (ht : ∀ᶠ i in U.f, k i ⊤ = ⊤) : Map X Y where
  micro := k
  mono := hm
  rk_eq x := tendsto_nhds_unique (Y.tendsto_rk _) <|
    (X.tendsto_rk x).congr' (hr.mono fun _ hi => (hi _).symm)
  mass_eq := tendsto_nhds_unique X.tendsto_mass <|
    Y.tendsto_mass.congr' (by
      filter_upwards [ht, hr] with i hi hj
      rw [← hi, hj])

end Map

end OAI.NumberTheory.Langlands.CutSeq

namespace OAI.NumberTheory.Langlands

open Filter (Tendsto)

namespace Shares

variable (B : Shares)

theorem avg_mono {f g : B → ℝ} (h : ∀ i, f i ≤ g i) :
    B.avg f ≤ B.avg g :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (B.wt i).property.le)

theorem avg_add (f g : B → ℝ) :
    B.avg (fun i => f i + g i) = B.avg f + B.avg g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (f g : B → ℝ) :
    B.avg (fun i => f i - g i) = B.avg f - B.avg g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_comm (C : Shares) (f : B → C → ℝ) :
    B.avg (fun b => C.avg (f b)) = C.avg (fun c => B.avg (fun b => f b c)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun b _ => mul_left_comm ..))

theorem rk_power_power (C : Shares) {L : Type*} [Lattice L] [Ranked L]
    (x : B.Power (C.Power L)) :
    rk x = B.avg (fun b => C.avg (fun c => rk ((x b).val c).val)) :=
  (B.rk_power x).trans (congrArg B.avg (funext (fun b => C.rk_power (x b).val)))

end Shares

variable {I : Type*} {U : UFrame I}

namespace Batch

variable (B : Batch U)

theorem tendsto_avg (f : ∀ i, B.shares i → ℝ) {c : ℝ}
    (h : ∀ s : B.Path, Tendsto (fun i => f i (s i)) U.f (nhds c)) :
    Tendsto (fun i => (B.shares i).avg (f i)) U.f (nhds c) := by
  have ht (s : B.Path) :
      Tendsto (fun i => (B.shares i).avg (fun _ => f i (s i))) U.f (nhds c) := by
    simpa only [Shares.avg_const, one_mul] using B.tendsto_total.mul (h s)
  choose lo _ hlo using fun i => Finset.exists_min_image Finset.univ (f i) Finset.univ_nonempty
  choose hi _ hhi using fun i => Finset.exists_max_image Finset.univ (f i) Finset.univ_nonempty
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (ht lo) (ht hi)
    (fun i => Shares.avg_mono _ (fun s => hlo i s (Finset.mem_univ _)))
    (fun i => Shares.avg_mono _ (fun s => hhi i s (Finset.mem_univ _)))

end Batch

namespace CutSeq

section

variable (X : CutSeq U) (B : Batch U)

theorem mass_power : (X.power B).mass = X.mass := by
  apply tendsto_nhds_unique (X.power B).tendsto_mass
  have he (i : I) :
      rk (⊤ : (X.power B).L i) = (B.shares i).total * rk (⊤ : X.L i) :=
    ((B.shares i).rk_power _).trans ((B.shares i).avg_const (rk (⊤ : X.L i)))
  simpa only [he, one_mul] using B.tendsto_total.mul X.tendsto_mass

/-- Extract a component along a path. -/
def column (x : (X.power B).Sec) (s : B.Path) : X.Sec :=
  fun i => (x i (s i)).val

theorem lim_power_le {x y : (X.power B).Sec}
    (h : ∀ s : B.Path, X.lim (X.column B x s) ≤ X.lim (X.column B y s)) :
    (X.power B).lim x ≤ (X.power B).lim y := by
  apply gap_eq_zero.mp
  apply tendsto_nhds_unique ((X.power B).tendsto_gap x y)
  refine (B.tendsto_avg (fun i b => gap (x i b).val (y i b).val)
    (fun s => ?_)).congr (fun i => ((B.shares i).gap_power ..).symm)
  simpa only [gap_eq_zero.mpr (h s)] using!
    X.tendsto_gap (X.column B x s) (X.column B y s)

theorem lim_power_eq {x y : (X.power B).Sec}
    (h : ∀ s : B.Path, X.lim (X.column B x s) = X.lim (X.column B y s)) :
    (X.power B).lim x = (X.power B).lim y :=
  le_antisymm (X.lim_power_le B (fun s => (h s).le)) (X.lim_power_le B (fun s => (h s).ge))

/-- Repeat a single cut in every slot. -/
def diagMap : Map X (X.power B) where
  micro i x := (B.shares i).vec (fun _ => x)
  mono := .of_forall (fun _ _ _ h _ => h)
  rk_eq x := by
    let y : (X.power B).Sec := fun i => (B.shares i).vec (fun _ => x i)
    apply tendsto_nhds_unique ((X.power B).tendsto_rk y)
    have he (i : I) : rk (y i) = (B.shares i).total * rk (x i) :=
      ((B.shares i).rk_power _).trans ((B.shares i).avg_const (rk (x i)))
    simpa only [he, one_mul] using B.tendsto_total.mul (X.tendsto_rk x)
  mass_eq := (X.mass_power B).symm

theorem isHom_diagMap : (X.diagMap B).IsHom :=
  Map.isHom_of_sup _ (.of_forall (fun _ _ _ => rfl))

/-- Limiting repetition. -/
def repeatHom : RankHom X.lat (X.power B).lat :=
  (X.diagMap B).hom (X.isHom_diagMap B)

@[simp] theorem repeatHom_scale : (X.repeatHom B).scale = 1 := rfl

theorem repeatHom_lim (x : X.Sec) :
    X.repeatHom B (X.lim x) =
      (X.power B).lim (fun i => (B.shares i).vec (fun _ => x i)) :=
  (X.diagMap B).map_lim x

end

namespace Map

variable {X Y : CutSeq U} (f : Map X Y) (B : Batch U)

/-- Act separately in each slot. -/
def power : Map (X.power B) (Y.power B) where
  micro i x := (B.shares i).vec (fun b => f.micro i (x b).val)
  mono := f.mono.mono fun _ hi _ _ h b => hi (h b)
  mass_eq := by rw [mass_power, mass_power, f.mass_eq]
  rk_eq x := by
    let y : (Y.power B).Sec := fun i => (B.shares i).vec (fun b => f.micro i (x i b).val)
    apply rk_lims_eq_of_sub (y := y)
    refine (B.tendsto_avg (fun i b => rk (y i b).val - rk (x i b).val)
      (fun s => f.tendsto_sub (X.column B x s))).congr (fun i => ?_)
    exact ((B.shares i).avg_sub _ _).trans
      (congrArg₂ _ ((B.shares i).rk_power (y i)).symm ((B.shares i).rk_power (x i)).symm)

theorem power_map_lim {x : (X.power B).Sec} {y : (Y.power B).Sec}
    (h : ∀ s : B.Path,
      f.map (X.lim (X.column B x s)) = Y.lim (Y.column B y s)) :
    (f.power B).map ((X.power B).lim x) = (Y.power B).lim y :=
  ((f.power B).map_lim x).trans (Y.lim_power_eq B (fun s =>
    (f.map_lim _).symm.trans (h s)))

theorem power_map_repeat (x : X.lat) :
    (f.power B).map (X.repeatHom B x) = Y.repeatHom B (f.map x) := by
  obtain ⟨x, rfl⟩ := X.lim_surjective x
  rw [repeatHom_lim, map_lim, f.map_lim, repeatHom_lim]
  rfl

theorem IsHom.power {f : Map X Y} (hf : f.IsHom) : (f.power B).IsHom := by
  intro x y
  obtain ⟨x, rfl⟩ := (X.power B).lim_surjective x
  obtain ⟨y, rfl⟩ := (X.power B).lim_surjective y
  rw [← map_sup, map_lim, map_lim, map_lim, ← map_sup]
  refine Y.lim_power_eq B (fun s => ?_)
  change Y.lim (f.send (X.column B x s ⊔ X.column B y s)) =
    Y.lim (f.send (X.column B x s) ⊔ f.send (X.column B y s))
  rw [map_sup, ← map_lim, ← map_lim, ← map_lim, map_sup, hf]

end Map

section

variable (X : CutSeq U) (B C : Batch U)

/-- Swap a pair of batch indices. -/
def swapMap : Map ((X.power B).power C) ((X.power C).power B) :=
  Map.ofExact
    (fun i x => (B.shares i).vec (fun b => (C.shares i).vec (fun c => ((x c).val b).val)))
    (.of_forall (fun _ _ _ h b c => h c b))
    (.of_forall (by
      intro i x
      let y : ((X.power C).power B).L i :=
        (B.shares i).vec (fun b => (C.shares i).vec (fun c => ((x c).val b).val))
      refine ((B.shares i).rk_power_power (C.shares i) (L := X.L i) y).trans
        (Eq.trans ?_ ((C.shares i).rk_power_power (B.shares i) (L := X.L i) x).symm)
      exact (B.shares i).avg_comm (C.shares i) (fun b c => rk ((x c).val b).val)))
    (.of_forall (fun _ => rfl))

theorem isHom_swapMap : (X.swapMap B C).IsHom :=
  Map.isHom_of_sup _ (.of_forall (fun _ _ _ => rfl))

theorem swapMap_repeat (x : (X.power B).lat) :
    (X.swapMap B C).map ((X.power B).repeatHom C x) =
      ((X.diagMap C).power B).map x := by
  obtain ⟨x, rfl⟩ := (X.power B).lim_surjective x
  rw [repeatHom_lim, Map.map_lim, Map.map_lim]
  rfl

theorem swapMap_power_diag (x : (X.power C).lat) :
    (X.swapMap B C).map (((X.diagMap B).power C).map x) =
      (X.power C).repeatHom B x := by
  obtain ⟨x, rfl⟩ := (X.power C).lim_surjective x
  rw [Map.map_lim, Map.map_lim, repeatHom_lim]
  rfl

end

end OAI.NumberTheory.Langlands.CutSeq
