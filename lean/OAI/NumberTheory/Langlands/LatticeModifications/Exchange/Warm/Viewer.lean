module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.PartyParty
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Mirror
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Insert
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Unit
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Spectator reading determined by unit spectator

Given enclosures at all spectators, choose them as an additive functor
by positive-grid lifting. Enclosures respect battery insertions, hence
a bounded charge scales with length.
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm

open Pair Rink
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {y : Hall S} {b : Booth y} {c : Cut b}

section
variable {s s' : S} {Z Z' : y.cat.ac}
  {f : Mor Z (y.w s)} {f' : Mor Z' (y.w s')}

private theorem ran (h : encloses c s f) (l : b.Label) :
    ((b.screen.view l).map f).range =
      ((y.atom (b.idx l)).run s).hom.push (y.real.sub (c.pad l s)) := by
  rw [← h.2, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]

private theorem lift (good : b.Good) (h : encloses c s f) (h' : encloses c s' f')
    (g : Mor s s') :
    ∃ a, a ≫ₐ f' = f ≫ₐ y.w.map g := by
  apply good.projects.good.lift h.1.source h'.1
  intro l
  change ((b.screen.view l).map _).range ≤ ((b.screen.view l).map f').range
  let v := y.atom (b.idx l)
  have nat : y.real.map (v.wire ◁ₐ g) ≫ₐ (v.run s').hom =
      (v.run s).hom ≫ₐ (b.screen.view l).map (y.w.map g) := v.compare.natural g
  have scale : y.real.Scales 1 := good.scale
  rw [AF.map_seq, Mor.range_seq, ran h, ran h', ← Mor.seq_push, ← nat,
    Mor.seq_push, ← scale.exact.sub_push]
  exact Mor.push_mono _ (AF.sub_mono _ (pad_preserved _ g _))

private theorem insert [TensorMeasured S] (good : b.Good)
    {B : S} {f : Mor Z (y.w (B ⊗ₒ s))}
    (hB : len S B = 1) (h : encloses c (B ⊗ₒ s) f) :
    encloses c s (f ≫ₐ (y.insert B s hB).hom) := by
  refine ⟨h.1.seq ⟨good.pos _, good.pos _, fun l => ?_⟩, fun l => ?_⟩
  · exact ((b.screen.view l).iso (y.insert B s hB)).hom_monic
  rw [AF.map_seq, Mor.range_seq, ran h, ← Mor.seq_push, ← Mor.seq_push]
  have eq : c.pad l (B ⊗ₒ s) = amp B (c.pad l s) := by
    rw [amp_eq]
    exact (cross_sub_l ..).symm
  rw [eq]
  exact good.insert l B s hB _

private theorem iso (good : b.Good)
    {g : Mor Z' (y.w s)} (h : encloses c s f) (h' : encloses c s g) :
    Nonempty (IsoA Z Z') := by
  obtain ⟨e,_⟩ := good.projects.good.mono_iso h'.1 h.1
    (fun l => (ran h l).trans (ran h' l).symm)
  exact ⟨e⟩

end

private theorem mk_fun (good : b.Good)
    (see : ∀ s, ∃ Z, ∃ f : Mor Z (y.w s), encloses c s f) :
    ∃ F : AF S y.cat.ac, ∀ s, ∃ f : Mor (F s) (y.w s), encloses c s f := by
  choose Z f h using see
  choose a eq using fun {s s'} g => lift good (h s) (h s') g
  refine ⟨{ obj := Z
            map := a
            map_aid := ?_
            map_seq := ?_
            map_add := ?_ }, fun s => ⟨f s, h s⟩⟩
  · intro s
    apply good.projects.good.mono_cancel (h s).1.source (h s).1
    rw [eq, AF.map_aid, Mor.seq_aid, Mor.aid_seq]
  · intro s t u g k
    apply good.projects.good.mono_cancel (h s).1.source (h u).1
    rw [eq, AF.map_seq, Mor.seq_assoc (a _), eq, ← Mor.seq_assoc (a _), eq, Mor.seq_assoc]
  · intro s t g k
    apply good.projects.good.mono_cancel (h s).1.source (h t).1
    rw [Mor.add_seq, eq, eq, eq, AF.map_add, Mor.seq_add]

section
variable [TensorMeasured S] (good : b.Good)
  {ψ : y.cat → ℝ}
  (charge : IsCharge ψ) {t : ℝ} (nonneg : 0 ≤ t)
  (bound : ∀ Z, |ψ Z| ≤ t * b.price.mass Z)
include good nonneg bound

private theorem estimate {s : S} {Z} {f : Mor Z (y.w s)} (h : encloses c s f) :
    |ψ (y.cat.unpack Z)| ≤ t * (1 / 250 * len S (y.wire b.box)) * len S s := by
  rw [mul_assoc, mul_assoc]
  refine (bound _).trans (mul_le_mul_of_nonneg_left ?_ nonneg)
  refine (good.projects.cost_pos h.1.source).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine ((len _).monic_le (h.1.monic _)).trans ?_
  refine ((len _).iso ((y.atom b.box).run s)).ge.trans ?_
  exact ((good.scale.len_eq _).trans (len_tObj ..)).le

include charge
variable [AllLengths S]

theorem viewer
    (see : ∀ s, ∃ Z, ∃ f : Mor Z (y.w s), encloses c s f)
    {s : S} {Z Z₀} {f : Mor Z (y.w s)} {f₀ : Mor Z₀ (y.w (tUnit S))}
    (h : encloses c s f) (h₀ : encloses c (tUnit S) f₀) :
    ψ (y.cat.unpack Z) = len S s * ψ (y.cat.unpack Z₀) := by
  obtain ⟨F,hF⟩ := mk_fun good see
  choose k hk using hF
  rw [charge.iso (iso good h (hk s)).some.untri,
      charge.iso (iso good h₀ (hk _)).some.untri]
  refine reduce (f := fun X => ψ (y.cat.unpack (F X))) ?_ ?_ ?_
    (fun X => estimate good nonneg bound (hk X)) s
  · intro X Y e
    exact charge.iso (F.iso e).untri
  · intro X Y
    exact (charge.iso (F.bipIso X Y).untri).trans (charge (y.cat.biprod_tri ..).ext)
  · intro B X hB
    exact charge.iso (iso good (insert good hB (hk _)) (hk X)).some.untri

theorem spectator (s : S) :
    ψ (y.cat.unpack (y.w s)) = len S s * ψ (y.cat.unpack (y.w (tUnit S))) := by
  have e (X) : encloses (b := b) (fun _ => ⊤) X (aid (y.w X)) := by
    refine ⟨⟨good.pos _, good.pos _, fun l => ?_⟩, fun l => ?_⟩
    · rw [AF.map_aid]; exact (IsoA.refl _).hom_monic
    rw [AF.map_aid, Mor.range_aid, Cut.pad, AF.sub_top, AF.sub_top, Mor.push_top]
    exact Mor.epic_iff_range.mp ((y.atom (b.idx l)).run X).inv_epic
  exact viewer good charge nonneg bound (fun X => ⟨_,_,e X⟩) (e _) (e _)

end

open Party

variable [TensorMeasured S] [AllLengths S] {M ι : Type} {x : Hall S}
  {τ : Type} [Finite τ] {d : τ → ℕ} {p : Panel d}
  {g : Game x y M ι} {m : Mosaic y p} {bgt : Budget} {P : Price y.cat} {t : ℝ}

theorem show_reading
    (tic : Ticket g.batch (m.booth bgt P) t) (charge : IsCharge g.ψ)
    (hy : y.batch.Good) (c : ∀ j, Sb (y.wire (m.tile j)))
    (showing : ∀ s, ∃ Z, ∃ f : Mor Z (y.w s), ∀ j, Shows (c j) s f)
    {s : S} {Z Z₀} {f : Mor Z (y.w s)} {f₀ : Mor Z₀ (y.w (tUnit S))}
    (hs : ∀ j, Shows (c j) s f) (unit : ∀ j, Shows (c j) (tUnit S) f₀) :
    g.ψ (y.cat.unpack Z) - g.ψ (y.cat.unpack (y.w s)) =
      len S s * (g.ψ (y.cat.unpack Z₀) - g.ψ (y.cat.unpack (y.w (tUnit S)))) := by
  rw [mul_sub]
  refine congrArg₂ (· - ·) ?_ (spectator tic.good charge tic.nonneg tic.bound s)
  refine viewer tic.good charge tic.nonneg tic.bound ?_
    (encloses_tiles m bgt c P hy s f hs) (encloses_tiles m bgt c P hy _ f₀ unit)
  intro X
  obtain ⟨_,k,hk⟩ := showing X
  exact ⟨_, k, encloses_tiles m bgt c P hy X k hk⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm
