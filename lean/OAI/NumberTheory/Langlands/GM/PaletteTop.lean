module

public import OAI.NumberTheory.Langlands.GM.Palette
public import OAI.NumberTheory.Langlands.GM.ConvergeWing
public import OAI.NumberTheory.Langlands.GM.WingMove

/-!
# Highest Fourier term on a coset
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}


open Filter Topology LAG

local notation "H" => idComp ℂ G
variable {g : (Matrix ι ι ℂ)ˣ}

structure Band (G : Subgroup Aˣ) (a g : Aˣ) : Prop where
  mem : g ∈ G
  diff : g * a⁻¹ ∈ idComp ℂ G

lemma Band.refl (h : a ∈ G) : Band G a a := ⟨h, by simp⟩

lemma Band.left (h : Band G a g) (hb : b ∈ H) : Band G a (b*g) :=
  ⟨G.mul_mem (idComp_le hb) h.mem, by rw [mul_assoc]; exact (H).mul_mem hb h.diff⟩

lemma Band.right (h : Band G a g) (hb : b ∈ H) : Band G a (g*b) := by
  have e := (Subgroup.mem_normalizer_iff.mp (le_normalizer_idComp h.mem) b).mp hb
  simpa using h.left e

namespace Palette

variable {f : (Matrix ι ι ℂ)ˣ → ℂ} (p : Palette G f)

def Top (a : Aˣ) (w : Weight G) : Prop :=
  ∀ g, Band G a g → ∀ v ∈ p.s, high w < high v → p.paint v g = 0

def shine (w : Weight G) (g : Aˣ) : ℂ :=
  ∑ v ∈ p.s, if high v = high w then p.paint v g else 0

variable {w : Weight G} {p}

lemma Top.tendsto (hp : p.Top a w) (h : ℕ → Aˣ) (ht : Tendsto h atTop (𝓝 g))
    (hm : ∀ n, Band G a (h n)) :
    Tendsto (fun n => f (arc G n * h n) / beacon G w ^ n) atTop (𝓝 (p.shine w g)) := by
  have e (n) : f (arc G n * h n) / beacon G w ^ n =
      ∑ v ∈ p.s, (beacon G v / beacon G w)^n * p.paint v (h n) := by
    rw [arc,p.sum _ _ (hm n).mem, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by rw [AddChar.pow_apply, div_pow]; ring
  simp_rw [e]
  apply tendsto_finsetSum
  intro v hv
  have hv' : Tendsto (fun n => p.paint v (h n)) atTop (𝓝 (p.paint v g)) :=
    ((p.reg v).continuous.tendsto g).comp ht
  rcases lt_trichotomy (high v) (high w) with hlt|he|hgt
  · simpa [hlt.ne] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (beacon_ratio hlt)).mul hv'
  · have e : beacon G v = beacon G w := by simp [beacon_apply,he]
    simpa [e,div_self (tor_ne _ _),he] using hv'
  · simp [fun n => hp _ (hm n) v hv hgt,hgt.ne']

lemma Has_arc (hc : HasCut G) (n) : arc G n ∈ H := hc.tor_comp _

lemma Top.down (hp : p.Top a w) (hc : HasCut G) (hf : CyclicOn G f)
    (hg : Band G a g) (hb : b ∈ DownWing G) :
    p.shine w (b*g) = p.shine w g := by
  have t₁ := hp.tendsto _ tendsto_const_nhds (fun _ => hg.left (hc.wing_comp hb))
  let x n := arc G n * b * (arc G n)⁻¹
  have xm (n) : x n ∈ H :=
    (H).mul_mem ((H).mul_mem (Has_arc hc n) (hc.wing_comp hb)) ((H).inv_mem (Has_arc hc n))
  have t₂ := hp.tendsto (fun n => g * x n)
    (show Tendsto _ _ (𝓝 g) by simpa [x] using (converge_down hb).const_mul g)
    (fun n => hg.right (xm n))
  have e (n) : f (arc G n * (b*g)) = f (arc G n * (g * x n)) := by
    rw [← mul_assoc _ g,
      hf _ (G.mul_mem (idComp_le (Has_arc hc n)) hg.mem) _ (idComp_le (xm n))]
    congr 1; unfold x; group
  simp_rw [e] at t₁
  exact tendsto_nhds_unique t₁ t₂

lemma Top.up (hp : p.Top a w) (hc : HasCut G) (hf : CyclicOn G f)
    (hg : Band G a g) (hb : b ∈ UpWing G) :
    p.shine w (g*b) = p.shine w g := by
  have t₁ := hp.tendsto _ tendsto_const_nhds (fun _ => hg.right (hc.wing_comp hb))
  let x n := (arc G n)⁻¹ * b * arc G n
  have xm (n) : x n ∈ H :=
    (H).mul_mem ((H).mul_mem ((H).inv_mem (Has_arc hc n)) (hc.wing_comp hb)) (Has_arc hc n)
  have t₂ := hp.tendsto (fun n => x n * g)
    (show Tendsto _ _ (𝓝 g) by simpa [x] using (converge_up hb).mul_const g)
    (fun n => hg.left (xm n))
  have e (n) : f (arc G n * (g*b)) = f (arc G n * (x n * g)) := by
    rw [← mul_assoc, hf _ (G.mul_mem (idComp_le (Has_arc hc n)) hg.mem) _
      (idComp_le (hc.wing_comp hb))]
    congr 1; unfold x; group
  simp_rw [e] at t₁
  exact tendsto_nhds_unique t₁ t₂
