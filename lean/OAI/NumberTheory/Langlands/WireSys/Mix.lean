module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.TensorPP.PPPi
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

/-!
# Binary mixture of wire systems

The cuts are pairs; rank is a positive mixture of ranks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

variable {C : Ac} [Tensor C] {W V : WireSys C}

/-- Recipe for mixing two systems. -/
structure Mix (W V : WireSys C) where
  a : ℝ
  b : ℝ
  left : 0 < a
  right : 0 < b
  sum : a + b = 1
  mass_eq (X : C) : W.mass X = V.mass X

namespace Mix

variable (m : W.Mix V) {X Y : C}

def blend (x y : ℝ) : ℝ := m.a * x + m.b * y

@[simp] theorem blend_self (x : ℝ) : m.blend x x = x := by
  rw [blend, ← add_mul, m.sum, one_mul]

theorem blend_add (x y z t : ℝ) :
    m.blend (x + y) (z + t) = m.blend x z + m.blend y t := by unfold blend; ring

theorem blend_sub (x y z t : ℝ) :
    m.blend (x - y) (z - t) = m.blend x z - m.blend y t := by unfold blend; ring

theorem blend_mul (x y z : ℝ) : m.blend (x * y) (x * z) = x * m.blend y z := by
  unfold blend; ring

theorem blend_mul_right (x y z : ℝ) : m.blend (x * z) (y * z) = m.blend x y * z := by
  unfold blend; ring

theorem blend_mono {x y z t : ℝ} (h : x ≤ y) (k : z ≤ t) : m.blend x z ≤ m.blend y t :=
  add_le_add (mul_le_mul_of_nonneg_left h m.left.le) (mul_le_mul_of_nonneg_left k m.right.le)

variable (W V) in
def factors : Bool → WireSys C := Bool.rec W V

variable (W V) in
def pp : PP C := PP.pi fun i => (factors W V i).toPP

variable (W V) in
def ten : TensorPP (pp W V).toRawPP :=
  TensorPP.pi fun i => (factors W V i).ten

def len : (pp W V).Length ℝ where
  val {X} p := m.blend (W.len (p false)) (V.len (p true))
  bot {X} := by
    change m.blend (W.len (⊥ : W.pred X)) (V.len (⊥ : V.pred X)) = _
    rw [W.len.bot, V.len.bot, blend_self]
  add f p := by erw [W.len.add f, V.len.add f, blend_add]; rfl

theorem len_top (X : C) : m.len (⊤ : (pp W V).pred X) = W.mass X := by
  change m.blend (W.mass X) (V.mass X) = _
  rw [m.mass_eq, blend_self]

theorem strict {p q : (pp W V).pred X} (h : p < q) : m.len p < m.len q := by
  have h₁ : (p false : W.pred X) ≤ q false := h.le _
  have h₂ : (p true : V.pred X) ≤ q true := h.le _
  rcases h₁.lt_or_eq with hl | he
  · exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (W.strict hl) m.left)
      (mul_le_mul_of_nonneg_left (rk_mono h₂) m.right.le)
  rcases h₂.lt_or_eq with hl | he'
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (rk_mono h₁) m.left.le)
      (mul_lt_mul_of_pos_left (V.strict hl) m.right)
  have e : p = q := by
    apply funext; intro i; cases i
    · exact he
    · exact he'
  exact (h.ne e).elim

/-- Mixture wire system. -/
def sys : WireSys C where
  toPP := pp W V
  len := m.len
  strict := fun _ _ _ h => m.strict h
  ten := ten W V
  len_unit := (m.len_top _).trans W.mass_unit
  len_cyl Y _ p := by
    rw [len_top]
    change m.blend (rk (W.ten.cyl Y (p false))) (rk (V.ten.cyl Y (p true))) = _
    erw [rk_cyl, rk_cyl, m.mass_eq, blend_mul_right]
    rfl

def fst : m.sys.Hom W := RawPP.proj (fun i => (factors W V i).toRawPP) false

def snd : m.sys.Hom V := RawPP.proj (fun i => (factors W V i).toRawPP) true

def pair (p : W.pred X) (q : V.pred X) : m.sys.pred X :=
  Bool.rec (motive := fun i => (factors W V i).pred X) p q

theorem mass (X : C) : m.sys.mass X = W.mass X := m.len_top _

theorem rank (p : m.sys.pred X) : rk p = m.blend (rk (m.fst p)) (rk (m.snd p)) := rfl

theorem distance (p q : m.sys.pred X) :
    dist p q = m.blend (dist (m.fst p) (m.fst q)) (dist (m.snd p) (m.snd q)) := by
  simp only [dist_eq_rdist, rdist_eq]
  rw [rank, rank, blend_sub]; rfl

@[simp] theorem fst_pair (p : W.pred X) (q : V.pred X) : m.fst (m.pair p q) = p := rfl
@[simp] theorem snd_pair (p : W.pred X) (q : V.pred X) : m.snd (m.pair p q) = q := rfl

theorem le_iff (p q : m.sys.pred X) : p ≤ q ↔ m.fst p ≤ m.fst q ∧ m.snd p ≤ m.snd q := by
  refine ⟨fun h => ⟨h false, h true⟩, fun h i => ?_⟩
  cases i
  · exact h.1
  · exact h.2

theorem pair_ext {p q : m.sys.pred X} (h : m.fst p = m.fst q) (k : m.snd p = m.snd q) : p = q :=
  le_antisymm ((m.le_iff ..).mpr ⟨h.le, k.le⟩) ((m.le_iff ..).mpr ⟨h.ge, k.ge⟩)

theorem pair_self (p : m.sys.pred X) : m.pair (m.fst p) (m.snd p) = p := m.pair_ext rfl rfl

theorem pair_mono {p p' : W.pred X} {q q' : V.pred X} (h : p ≤ p') (k : q ≤ q') :
    m.pair p q ≤ m.pair p' q' := (m.le_iff ..).mpr ⟨h, k⟩

theorem fst_cyl (Y : C) (p : m.sys.pred X) :
    m.fst (m.sys.ten.cyl Y p) = W.ten.cyl Y (m.fst p) := rfl

theorem snd_cyl (Y : C) (p : m.sys.pred X) :
    m.snd (m.sys.ten.cyl Y p) = V.ten.cyl Y (m.snd p) := rfl

/-- Embedding jointly in both components. -/
def emb {U : WireSys C} (f : U.Emb W) (g : U.Emb V) : U.Emb m.sys where
  app p := m.pair (f p) (g p)
  app_top := m.pair_ext f.app_top g.app_top
  app_bot := m.pair_ext f.app_bot g.app_bot
  app_inf p q := m.pair_ext (f.app_inf p q) (g.app_inf p q)
  app_sup p q := m.pair_ext (f.app_sup p q) (g.app_sup p q)
  app_map r p := m.pair_ext (f.app_map r p) (g.app_map r p)
  app_pre r q := m.pair_ext (f.app_pre r q) (g.app_pre r q)
  app_cyl Y _ p := m.pair_ext (f.app_cyl Y p) (g.app_cyl Y p)
  rk_app p := by rw [rank, fst_pair, snd_pair, f.rk_app, g.rk_app, blend_self]

theorem emb_app {U : WireSys C} (f : U.Emb W) (g : U.Emb V) (p : U.pred X) :
    m.emb f g p = m.pair (f p) (g p) := rfl

open Filter Topology

theorem uniform_fst : UniformContinuous (m.fst.app (X := X)) := by
  rw [Metric.uniformContinuous_iff]
  refine fun ε h => ⟨m.a * ε, mul_pos m.left h, fun p q hp => ?_⟩
  rw [distance, blend] at hp
  apply lt_of_mul_lt_mul_left _ m.left.le
  exact (le_add_of_nonneg_right (mul_nonneg m.right.le dist_nonneg)).trans_lt hp

theorem uniform_snd : UniformContinuous (m.snd.app (X := X)) := by
  rw [Metric.uniformContinuous_iff]
  refine fun ε h => ⟨m.b * ε, mul_pos m.right h, fun p q hp => ?_⟩
  rw [distance, blend] at hp
  apply lt_of_mul_lt_mul_left _ m.right.le
  exact (le_add_of_nonneg_left (mul_nonneg m.left.le dist_nonneg)).trans_lt hp

instance [W.Complete] [V.Complete] : m.sys.Complete where
  completeSpace X := by
    apply Metric.complete_of_cauchySeq_tendsto
    intro u hu
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (m.uniform_fst.comp_cauchySeq hu)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (m.uniform_snd.comp_cauchySeq hu)
    refine ⟨m.pair x y, ?_⟩
    rw [Metric.tendsto_nhds] at hx hy ⊢
    intro ε he
    have h : 0 < ε / 2 := half_pos he
    apply ((hx _ h).and (hy _ h)).mono
    intro n hn
    rw [distance, fst_pair, snd_pair]
    exact (m.blend_mono hn.1.le hn.2.le).trans_lt (by rw [blend_self]; exact half_lt_self he)

end Mix
end OAI.NumberTheory.Langlands.WireSys
