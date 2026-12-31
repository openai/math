module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Badge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Band
public import OAI.NumberTheory.Langlands.ED.Code.Unary

/-! 
Curve tapes

A curve follows one probe through the grid. Its code at each origin
takes into account the badge's width. The twist and winding phase
vary as one moves the origin; readout in the fixed category undoes the
badge width and leaves just the deck law for external width.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space

section

variable {ι : Type} (g : ι → K0)

/-- Section condition after restoring the gauge. -/
def viaGauge (V : Submodule K0 (ι → K0)) : Submodule K0 (ι → K0) :=
  V.comap (LinearMap.mulRight K0 g)

lemma mem_viaGauge {V : Submodule K0 (ι → K0)} {f} :
    f ∈ viaGauge g V ↔ f * g ∈ V := .rfl

lemma finrank_viaGauge (hg : ∀ i, g i ≠ 0) (V : Submodule K0 (ι → K0)) :
    Module.finrank K0 (viaGauge g V) = Module.finrank K0 V := by
  let e := LinearMap.mulRight K0 g
  let e' : viaGauge g V →ₗ[K0] V := e.restrict (fun _ h => h)
  refine (LinearEquiv.ofBijective e' ?_).finrank_eq
  constructor
  · exact fun _ _ h => Subtype.ext <| funext fun i =>
      mul_right_cancel₀ (hg i) (congrFun (congrArg Subtype.val h) i)
  · intro f
    have he : (f.val / g) * g = f.val := funext fun i => div_mul_cancel₀ _ (hg i)
    exact ⟨⟨_, (mem_viaGauge g).mpr (he.symm ▸ f.property)⟩, Subtype.ext he⟩

end

lemma distinct (I : Type) [Finite I] :
    ∃ e : I → P, Function.Injective (red ∘ e) := by
  let := Fintype.ofFinite I
  let m : I ↪ DeckMod := (Fintype.equivFin I).toEmbedding.trans <|
    Fin.valEmbedding.trans (Infinite.natEmbedding DeckMod)
  choose e he using fun i => red_surjective (m i)
  exact ⟨e, by rw [show red ∘ e = m from funext he]; exact m.injective⟩

variable {L : Type} [AddCommGroup L] [Phases] [Division] [TorsionData] [UnaryLaws]

namespace Badge

variable (b : Badge L)

def scroll (x : L) (d : ℤ) (u : P) (p : b.Pts) : Submodule K0 (P → K0) :=
  viaGauge (fun s => b.c (b.path x p s)) (code (d + b.q x) (u + b.tw x p))

omit [UnaryLaws] in
lemma mem_scroll {x d u p f} :
    f ∈ b.scroll x d u p ↔
      (fun s => f s * b.c (b.path x p s)) ∈ code (d + b.q x) (u + b.tw x p) := .rfl

lemma scroll_detect {J : Type} [Fintype J] {e : J → P} {x d u p f}
    (he : Function.Injective (red ∘ e)) (hd : d + b.q x < Fintype.card J)
    (hf : f ∈ b.scroll x d u p) (hz : ∀ j, f (e j) = 0) : f = 0 := by
  let F : code _ _ := ⟨_, (b.mem_scroll).mp hf⟩
  have : F = 0 := eval_injective _ he hd (by ext; simp [F, hz])
  exact funext fun s => (mul_eq_zero.mp (congrFun (congrArg Subtype.val this) s)).resolve_right
    (b.ne _)

def track (x : L) (d : ℤ) (u : P) : Band P b.Ids where
  code r := b.scroll x d u (origin r)
  finite := by
    classical
    obtain ⟨e, he⟩ := distinct (Fin ((d + b.q x).toNat+1))
    refine ⟨Finset.univ.image e, fun r f hf hz => b.scroll_detect he ?_ hf (fun j =>
      hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩
    rw [Fintype.card_fin]
    omega
  adr := b.adr x

variable {x : L} {d : ℤ} {u : P}

lemma track_test {J : Type} [Fintype J] {e : J → P}
    (he : Function.Injective (red ∘ e)) (hd : d + b.q x < Fintype.card J) :
    (b.track x d u).test e :=
  fun _ _ hf => b.scroll_detect he hd hf

lemma track_rank (hd : 0 < d + b.q x) (u r) :
    Module.finrank K0 ((b.track x d u).code r) = (d + b.q x).toNat :=
  (finrank_viaGauge _ (fun _ => b.ne _) _).trans (UnaryLaws.finrank hd _)

variable [PhaseLaws]

lemma scroll_le {p p'} (h : redV p = redV p') :
    b.scroll x d u p ≤ b.scroll x d u p' := by
  obtain ⟨l, hl, rfl⟩ := redV_eq h
  intro f hf
  rw [mem_scroll, b.tw_add, ← add_assoc]
  convert Submodule.smul_mem _ (deck b.B 0 l p)
    (code_phase ((b.mem_scroll).mp hf) (b.tw_period x hl)) using 1
  funext s
  rw [b.c_origin_add _ _ hl, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

lemma track_at (x d u) (p) :
    (b.track x d u).code (redV p) = b.scroll x d u p :=
  le_antisymm (b.scroll_le (red_origin _)) (b.scroll_le (red_origin _).symm)

lemma seed_deck (w : (b.track x d u).Seed) (r) (s) {l} (hl : Period l) :
    (w r).val (s + l) = multiplier d u l s * (w r).val s := by
  have hz := (mem_code.mp ((b.mem_scroll).mp (w r).property)).1 s l hl
  apply mul_right_cancel₀ (b.ne (b.path x (origin r) (s + l)))
  dsimp only at hz
  rw [hz, b.c_time_add _ _ _ hl]
  simp only [multiplier, zpow_add₀ (delta_ne _), Int.cast_add, add_mul]
  rw [add_add_add_comm, phase_add_right]
  ring

end Badge

namespace Tile

variable {C : Ac} [Space C] [Abel C] {X : C} (t : Tile L X)

def roll (x : L) (d : ℤ) (u : P) := (t.badge.track x d u).tape t.grid

variable {x : L} {d : ℤ} {u : P}

abbrev act (w : (t.badge.track x d u).Seed) := (t.badge.track x d u).send t.grid w

lemma weave : (t.roll x d u).Weave (t.act (x:=x) (d:=d) (u:=u)) := Band.weave ..

omit [Abel C] in
lemma act_def (w : (t.badge.track x d u).Seed) (s) :
    t.act w s = t.move x s (fun r => (w r).val s) := rfl

lemma roll_detect {J : Type} [Fintype J] {e : J → P}
    (he : Function.Injective (red ∘ e)) (hd : d + t.q x < Fintype.card J)
    {f} (hf : f ∈ t.roll x d u) (hz : ∀ j, f (e j) = 0) : f = 0 :=
  Band.detect _ _ (t.badge.track_test he hd) hf hz

lemma roll_mass [Measured C] (hd : 0 < d + t.q x) (u) :
    (t.roll x d u).mass = ((d : ℝ) + t.q x) * len C X := by
  refine (Band.mass _ _ (t.badge.track_rank hd u)).trans ?_
  unfold q
  congr 1
  exact_mod_cast Int.toNat_of_nonneg hd.le

omit [Abel C] [Division] [TorsionData] [UnaryLaws] in
lemma smul_move (x s f) (a : K0) :
    a • t.move x s f = t.move x s (fun r => a * f r) := by
  show _ = t.move x s (a • f)
  simp [move, Grid.move]

omit [Abel C] in
lemma act_deck [PhaseLaws] (w : (t.badge.track x d u).Seed) (s) {l} (hl : Period l) :
    t.act w (s + l) = multiplier d u l s • t.act w s := by
  rw [act_def, act_def, smul_move]
  simp only [move, t.badge.adr_add, t.badge.adr_period _ hl, add_zero,
    t.badge.seed_deck w _ _ hl]

lemma roll_deck [PhaseLaws] {f} (hf : f ∈ t.roll x d u) (s) {l} (hl : Period l) :
    f (s + l) = multiplier d u l s • f s := by
  obtain ⟨J, _, w, y, hy⟩ := t.weave.expand hf
  simp [hy, t.act_deck _ _ hl, Finset.smul_sum]

end Tile

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
