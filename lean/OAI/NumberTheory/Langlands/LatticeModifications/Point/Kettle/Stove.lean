module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Kettle
import Mathlib.Tactic.Linarith

/-!
# Etching mixed charges
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Kettle
open Wall Insertion

variable {X B I : Type*} [Fintype B] [LinearOrder I] [OrderTop I] [Fintype I]
  {w : Bean X B I} {f : Flare I} (k : Kettle w f)
  {J : Type*} [LinearOrder J] [Fintype J] (s : Flare.Shifted f J)

variable {Z : Type*} {R : Roster} {S : Shape R} {D : Till S Z}

def forge (π : Z → X) : Forge Z J (Shade I) :=
  ⟨fun z ↦ s.grid (k.x (π z))⟩

def blend (L : B → D.Horizon) :=
  ∑ b, k.m () b • L b

def chunk (L : B → D.Horizon) :=
  (1 / f.w) • k.blend L

structure TrueGold : Prop where
  slope c : Till.Cash (f.mul c)
  plug c : Till.Cash (f.plug c)
  intercept j c : Till.Cash (s.intercept j c)

variable (ts : TrueGold s)
  {π : Z → X} {L : B → D.Horizon}
  (d : D.Good) (e : w.Etched D π k.u L)
include ts e d

lemma etch (j c) :
    D.Etch (k.chunk L) ((k.forge s π).cost j c) {z | k.Buff (π z) c} := by
  have X0 := fun i ↦ e.blend k.mix () i
  have seg := ((X0 c.idx).mono (show {z | k.Buff (π z) c} ⊆ _ from
    fun _ h => h.1)).smul (ts.slope c) (by
      by_cases h : c = Shade.tip
      · subst c; exact le_rfl
      exact (f.mul_pos c h).le)
  have filler : D.Etch (f.plug c • k.blend L)
      (f.plug c • fun z => k.x (π z) ⊤) {z | k.Buff (π z) c} := by
    by_cases h : f.plug c = 0
    · simp only [h,zero_smul]
      exact Till.etch_zero
    exact ((X0 ⊤).smul (ts.plug c) (f.plug_nonneg c)).mono (fun _ b => b.2 h)
  have h := ((d.etch_const (ts.intercept j c)).add seg).add filler
  simp only [zero_add,blend,← add_smul,Flare.plug,add_sub_cancel] at h
  suffices (k.forge s π).cost j c =
      (fun _ => s.intercept j c) + (f.mul c • fun z => k.x (π z) c.idx) +
        (f.plug c • fun z => k.x (π z) ⊤) by
    rw [this]; exact h
  funext z
  change (s.grid _).cost _ _ =
    s.intercept j c + f.mul c * k.x (π z) c.idx + f.plug c * k.x (π z) ⊤
  simp only [Flare.Shifted.grid,Shift.grid,Flare.flower,Flare.Shifted.intercept]
  rw [f.toll_linear (k.x _) c]
  ac_rfl

lemma good : (k.forge s π).Good D (fun _ => k.chunk L) s.τ where
  nonneg := s.tol.le
  etch j c := (k.etch s ts d e j c).mono fun _ h => k.buff (s.close_hot (k.glow _) h)

lemma wide_gold {cp : (k.forge s π).Coupon} {M}
    (dim : 0 < w.F.r)
    (b : cp.Budget D (fun _ => k.chunk L) M)
    (l : ∀ A ∈ cp.collect, Chamber w.F.r A ∧ Shade.tip ∈ colors A)
    (small : 2*cp.κ*(w.F.r+1) ≤ f.D * f.slack / 2) :
    cp.Good D (fun _ => k.chunk L) M where
  toBudget := b
  allowance {A} hA j _ c hc := (k.etch s ts d e j c).valid.mono (fun z hz => by
    obtain ⟨ch,lo⟩ := l _ hA
    exact k.wide_buff s dim ch ((mul_le_mul_of_nonneg_right
      (b.toFair.deficit hz).le (by positivity)).trans small) lo ((mem_colors c).mpr ⟨j,hc⟩))
