module
public import OAI.NumberTheory.Langlands.DG.Performance.Splash
public import OAI.NumberTheory.Langlands.Reservoir.River.Rock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Loom
import OAI.NumberTheory.Langlands.Wires.RunningPeriod
import OAI.NumberTheory.Langlands.Price.SeqMap
import OAI.NumberTheory.Langlands.WaterwayPebble
import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor
import OAI.NumberTheory.Langlands.PeriodFee

/-! A period-clearing loom in the ambient vessel. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Performance
open scoped Ac
open _root_.CategoryTheory

variable {D : DGCat.{0}} [Stable D] {A : Ac.{0}} [Tensor A]
  (s : Performance D A) {a b c : A}
local notation "x" X:max => D.triCat.pack X

/-- Exact type as actor's carrier objects. -/
abbrev ripple (f : Mor a b) (X : D.Obj) :
    (s.actor a).h.obj X ⟶ (s.actor b).h.obj X := s.splash f X

lemma ripple_seq (f : Mor a b) (g : Mor b c) (X) :
    s.ripple (f ≫ₐ g) X = s.ripple f X ≫ s.ripple g X :=
  congrArg Mor.untri ((s.action.left (x X)).map_seq f g)

lemma ripple_aid (a X) : s.ripple (aid a) X = 𝟙 _ :=
  congrArg Mor.untri ((s.action.left (x X)).map_aid a)

lemma ripple_zero (a b X) : s.ripple (0 : Mor a b) X = 0 :=
  congrArg Mor.untri ((s.action.left (x X)).map_zero a b)

def roller (a b X) :
    (s.actor b).h.obj ((s.actor a).h.obj X) ≅ (s.actor (a ⊗ₒ b)).h.obj X :=
  (s.action.assoc (x X) a b).untri

lemma roll_right (f : Mor a b) (c X) :
    (s.actor c).h.map (s.ripple f X) ≫ (s.roller b c X).hom =
      (s.roller a c X).hom ≫ s.ripple (f ▷ₐ c) X := by
  have h := s.action.assoc_nat (aid (x X)) f (aid c)
  rw [s.actor_map] at h
  exact congrArg Mor.untri h

lemma roll_left (f : Mor a b) (c X) :
    s.ripple f ((s.actor c).h.obj X) ≫ (s.roller c b X).hom =
      (s.roller c a X).hom ≫ s.ripple (c ◁ₐ f) X := by
  have h := s.action.assoc_nat (aid (x X)) (aid c) f
  rw [s.action.map_aid] at h
  exact congrArg Mor.untri h

def rBraid (a b X) :
    (s.actor (a ⊗ₒ b)).h.obj X ≅ (s.actor (b ⊗ₒ a)).h.obj X :=
  ((s.action.left (x X)).iso (tBraid a b)).untri

lemma rBraid_nat (f : Mor a b) (c X) :
    s.ripple (f ▷ₐ c) X ≫ (s.rBraid b c X).hom =
      (s.rBraid a c X).hom ≫ s.ripple (c ◁ₐ f) X := by
  change _ ≫ s.ripple (tBraid b c).hom X = s.ripple (tBraid a c).hom X ≫ _
  rw [← ripple_seq, ← ripple_seq, tBraid_nat]

def switchRipple (a b X) :
    (s.actor b).h.obj ((s.actor a).h.obj X) ≅ (s.actor a).h.obj ((s.actor b).h.obj X) :=
  s.roller a b X ≪≫ s.rBraid a b X ≪≫ (s.roller b a X).symm

lemma switchRipple_nat (f : Mor a b) (c X) :
    (s.actor c).h.map (s.ripple f X) ≫ (s.switchRipple b c X).hom =
      (s.switchRipple a c X).hom ≫ s.ripple f ((s.actor c).h.obj X) := by
  rw [← cancel_mono (s.roller c b X).hom, Category.assoc, Category.assoc, roll_left]
  simp [switchRipple]
  rw [← Category.assoc, roll_right, Category.assoc, rBraid_nat]

end OAI.NumberTheory.Langlands.DG.Performance

end
end

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Reservoir.River
open scoped Ac
open LatticeModifications Bench Thread Filter

variable {I : Type} {R : River I} {U : UFrame I}
variable {a b c : R.thread U}

def Tint (f g : Mor a b) : Prop :=
  ∀ᶠ i in U.f, Thread.wire f i = Thread.wire g i

private lemma factor_cloud (A : Cloud) [QLinear A.C] {x : A.bench.N} {d : ℝ}
    {f g : Mor x x}
    (hf : A.center.W.Period (A.bench.F.map f) d)
    (hg : A.center.W.Period (A.bench.F.map g) d) :
    ∃ u, A.bench.F.map f ≫ₐ A.bench.F.map u = A.bench.F.map g := by
  obtain ⟨k, hk⟩ := hf.factor_left hg.delay
  have hmk (m) : A.bench.s.move m k = k := by
    apply hf.reaches.cancel
    have e := congrArg (A.bench.s.move m) hk
    erw [A.bench.s.move_seq, A.bench.s.move_passive, A.bench.s.move_passive] at e
    exact e.trans hk.symm
  obtain ⟨u, hu⟩ := A.bench_maximal k (fun {_ _} _ => (hmk _).trans (hmk _).symm)
  exact ⟨u, by rw [hu]; exact hk⟩

variable {f g : Mor a a} {d : ℝ}

private abbrev wf (R : River I) (U : UFrame I) (i : I) :=
  (fiber U R.bench i).toAF.seq (R.P i).W.wire

private lemma discharge (hf : R.IsPeriod U f d) (hg : R.IsPeriod U g d) :
    ∃ u, Tint (f ≫ₐ u) g := by
  choose! u e using fun (i : I) =>
    factor_cloud (R.A i) (f := (fiber ..).map f) (g := (fiber ..).map g) (d := d)
  refine ⟨U.feedMor R.P a a u, (hf.and hg).mono fun i z => ?_⟩
  exact ((wf R U i).map_seq f _).trans (e i z.1 z.2)

private lemma retract (hf : R.IsPeriod U f d) {u v}
    (hu : Tint (f ≫ₐ u) g) (hv : Tint (g ≫ₐ v) f) :
    Tint (u ≫ₐ v) (aid a) := by
  filter_upwards [hf, hu, hv] with i hi r s
  let W := wf R U i
  change W.map (f ≫ₐ u) = W.map g at r
  change W.map (g ≫ₐ v) = W.map f at s
  apply hi.reaches.cancel
  change W.map f ≫ₐ W.map (u ≫ₐ v) = W.map f ≫ₐ W.map (aid a)
  rw [← W.map_seq, ← Mor.seq_assoc, W.map_seq, r, ← W.map_seq, s, W.map_aid, Mor.seq_aid]

lemma IsPeriod.sluice (hf : R.IsPeriod U f d) (hg : R.IsPeriod U g d) :
    ∃ u v, Tint (f ≫ₐ u) g ∧ Tint (u ≫ₐ v) (aid a) ∧ Tint (v ≫ₐ u) (aid a) := by
  obtain ⟨u, hu⟩ := discharge hf hg
  obtain ⟨v, hv⟩ := discharge hg hf
  exact ⟨u, v, hu, retract hf hu hv, retract hg hv hu⟩

lemma IsPeriod.wr (hf : R.IsPeriod U f d) (b) :
    R.IsPeriod U (f ▷ₐ b) d :=
  hf.mono fun i hi => by
    have z := hi.wr (R.P i).R (b.1 i)
    erw [(R.P i).R.active.wr_passive] at z
    exact z

lemma IsPeriod.wl (hf : R.IsPeriod U f d) (b) :
    R.IsPeriod U (b ◁ₐ f) d :=
  hf.mono fun i hi => by
    have z := hi.wl (R.P i).R (b.1 i)
    erw [(R.P i).R.active.wl_passive] at z
    exact z

end OAI.NumberTheory.Langlands.Reservoir.River

end
end

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Reservoir.River
open scoped Ac
open LatticeModifications Bench Thread Filter
open _root_.CategoryTheory DG

variable {I : Type} {R : River I} {U : UFrame I}
variable {a b c : R.thread U}

variable {E : DGCat.{0}} [Stable E] {Q : Price E.triCat}
  {s : Performance E (R.thread U)}

structure Sea (Q : Price E.triCat) (s : Performance E (R.thread U)) : Prop where
  factor (a : R.thread U) : Q.Factor Q (fun X => s.action X a) (Thread.wt a)
  respects {a b : R.thread U} {f g : Mor a b} : Tint f g → ∀ X, s.ripple f X = s.ripple g X

namespace Sea
variable (h : Sea Q s)
include h

lemma display (ha : wt a = 1) : Q.Display Q (s.actor a).h :=
  s.actor_display Q (ha ▸ h.factor a)

lemma cost_actor (f : Mor a b) (hc : wt c = 1) (X) :
    Q.cost (s.ripple f ((s.actor c).h.obj X)) = Q.cost (s.ripple f X) :=
  (Q.cost_square (s.switchRipple_nat f c X)).trans ((h.display hc).cost _)

variable {f : Mor a a} {g : Mor b b} {d : ℝ}

private lemma clamp {k : Mor a a} (hf : R.IsPeriod U f d) (hk : R.IsPeriod U k d) (X) :
    ∃ e : (s.actor a).h.obj X ≅ (s.actor a).h.obj X, s.ripple f X ≫ e.hom = s.ripple k X := by
  obtain ⟨u, v, w, z, t⟩ := hf.sluice hk
  exact ⟨⟨s.ripple u X, s.ripple v X,
    by rw [← s.ripple_seq, h.respects z, s.ripple_aid],
    by rw [← s.ripple_seq, h.respects t, s.ripple_aid]⟩,
    (s.ripple_seq ..).symm.trans (h.respects w X)⟩

lemma valve (hf : R.IsPeriod U f d) (hg : R.IsPeriod U g d) (X) :
    ∃ e : (s.actor b).h.obj ((s.actor a).h.obj X) ≅
        (s.actor b).h.obj ((s.actor a).h.obj X),
      (s.actor b).h.map (s.ripple f X) ≫ e.hom = s.ripple g ((s.actor a).h.obj X) := by
  obtain ⟨e, he⟩ := h.clamp (hf.wr b) (hg.wl a) X
  refine ⟨s.roller a b X ≪≫ e ≪≫ (s.roller a b X).symm, ?_⟩
  rw [← cancel_mono (s.roller a b X).hom, s.roll_left]
  simp
  rw [← Category.assoc, s.roll_right, Category.assoc, he]

lemma cost (hf : R.Rock U f d) (hg : R.Rock U g d) (X) :
    Q.cost (s.ripple f X) = Q.cost (s.ripple g X) := by
  obtain ⟨e, he⟩ := h.valve hf.annual hg.annual X
  rw [← h.cost_actor g hf.wt₁, ← he, Q.cost_comp_iso, (h.display hg.wt₁).cost]

end Sea
end OAI.NumberTheory.Langlands.Reservoir.River

end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir.River
open scoped Ac
open LatticeModifications Bench Thread Filter

variable {I : Type} (R : River I) (U : UFrame I)

/-- One exact bell each width, fixed independently of scene. -/
structure Bell (d : Width) where
  a : R.thread U
  g : Mor a a
  rock : R.Rock U g d
  rank (i) : (R.bench i).rank (a.1 i) = 1
  period (i) : (R.P i).W.Period (Thread.wire g i) d

private theorem bell_exists (d : Width) : Nonempty (R.Bell U d) := by
  obtain ⟨a, g, h, k⟩ := R.hard_rock U d
  exact ⟨⟨a, g, h, fun i => (k i).1, fun i => (k i).2⟩⟩

@[no_expose] def bell (d : Width) : R.Bell U d := (bell_exists R U d).some

end OAI.NumberTheory.Langlands.Reservoir.River
end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir.River
open scoped Ac
open LatticeModifications Bench Thread Filter
open ArithmeticShtukas.Sleeve _root_.CategoryTheory DG
variable {I : Type} {R : River I} {U : UFrame I}
variable {E : DGCat.{0}} [Stable E] {Q : Price E.triCat}
  {s : Performance E (R.thread U)}

namespace Bell

variable {d : Width} (b : R.Bell U d)

def chime : (n : ℕ) → Mor b.a b.a
  | 0 => aid b.a
  | n+1 => chime n ≫ₐ b.g

lemma rock_chime (n : ℕ) : R.Rock U (b.chime n) (n * (d : ℝ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact .aid b.rock.wt₁
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact ih.seq b.rock (mul_nonneg (by positivity) d.property.le) d.property.le

lemma power_ripple (n : ℕ) (X) :
    power (s.ripple b.g X) n = s.ripple (b.chime n) X := by
  induction n with
  | zero => rw [power_zero, chime, s.ripple_aid]
  | succ n ih => rw [power_succ, ih, chime, s.ripple_seq]

variable (s) in
def buzz : (s.actor b.a).h ⟶ (s.actor b.a).h where
  app := s.ripple b.g
  naturality {X Y} f := by
    obtain ⟨t, ht⟩ : ∃ t : s.actor b.a ⟶ s.actor b.a, ∀ X, atV t X = s.ripple b.g X :=
      s.atV_arrow _
    rw [← ht, ← ht]
    exact atV_nat t f

lemma power_susp (n : ℕ) {X Y} (h : E.triCat.susp X Y) :
    power (s.ripple b.g Y) n = 0 ↔ power (s.ripple b.g X) n = 0 := by
  obtain ⟨t, ht⟩ : ∃ t : s.actor b.a ⟶ s.actor b.a,
      ∀ X, atV t X = s.ripple (b.chime n) X :=
    s.atV_arrow _
  rw [b.power_ripple, b.power_ripple, ← ht, ← ht]
  exact atV_susp_zero_iff t h

end Bell

def Sea.loom (h : Sea Q s) : Loom Q where
  T d := (s.actor (R.bell U d).a).h
  g d := (R.bell U d).buzz s
  display d := h.display (R.bell U d).rock.wt₁
  fee d :=
    let z := h.display (R.bell U d).rock.wt₁
    s.fee (R.bell U d).g z z
  nil_susp d n _ _ := (R.bell U d).power_susp n

end OAI.NumberTheory.Langlands.Reservoir.River
end
end
