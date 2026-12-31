module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Embers
import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Base.FaceCosts
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.GoldRuns
import OAI.NumberTheory.Langlands.LatticeModifications.Carbonization
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Wires
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Square completion and single insertion laws

Via bare-cube prices, respectively single-insertion prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open Filter Supply Vacuum Custodian
open Mirror (Gear)
open Pillar (Orchard Cash addC)
open scoped Ac _root_.Topology

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {σ : Type}

open Fire

namespace Hearth

variable {H : Shelf} {Z : Finset ℕ} {b : Books g}
variable {P : Orchard σ} {x : Badges → σ → ℝ} {W : Wallet U g P.S b}
variable {L : Shelves g} {t : ℝ → ℝ} {D : ℝ} {r : I → RateCard}
local notation "ok" => Allowed H.inventory Z


private lemma absorb {r D x y ε : ℝ} (hd : 0 < D)
    (hi : x ≤ r + ε/2)
    (lo : D * r ≤ D * y + D * (ε/2)) :
    x - y ≤ 0 + ε := by
  rw [← mul_add] at lo
  rw [zero_add]
  apply sub_le_iff_le_add'.mpr
  exact hi.trans ((add_le_add ((mul_le_mul_iff_right₀ hd).mp lo) le_rfl).trans_eq
    (by rw [add_assoc,add_halves]))

lemma light [EpisodeKit] (h : Hearth H Z P x W L t D r)
    {A B C} (ha : ok A) (hb : ok B)
    (m : CatWords A B C) (lag : H.Lags B A)
    (w : Move (b.v B))
    (hw : ∀ᶠ i in U.f, Open (g i).c.rank (w i)) :
    AtMost U (fun i => (g i).c.counter.loss (Palet.plug (w i).val ((b i).mul A B C)) /
      (r i).unit A) 0 := by
  have hc := h.toys.ok_cat m ha hb
  have hero := h.hero hb (show Breeze U b B w from ⟨1,one_pos,
    hw.mono fun _ hi => .atom ⟨hi,one_smul ..⟩⟩)
  have room : (W C).crate.Room (addC (0+0) D) :=
    ⟨fun _ => by simpa [addC] using h.pos.le,D,h.deep hc,fun _ => by simp [addC]⟩
  have z : (W A).crate.Room 0 := ⟨le_rfl,D,h.deep ha,fun _ => h.pos.le⟩
  have paid := (hero.profit ha hc m lag).mono (h.live ha).valid h.pos room
    (Register.Printable.full (h.trusted.promising ha).printable z)
    (Register.Printable.full (h.trusted.promising hc).printable room)
  intro ε he
  have a := (h.rank ha).eventually (ge_mem_nhds (lt_add_of_pos_right _ (half_pos he)))
  filter_upwards [a,paid _ (mul_pos h.pos (half_pos he)),hero.rank,h.meter ha,h.width]
    with i hi lo rk unit fit
  rw [Cost.loss,sub_div]
  apply absorb h.pos (r := P.gross (x A))
  · change (g i).c.rank _ / _ ≤ _
    change (g i).c.rank _ = _ at rk
    rw [(g i).c.isRank.tensor,rk,mul_one]
    exact hi
  apply le_trans lo
  rw [unit,← mul_div_assoc D ((g i).c.counter.cost _)]
  refine add_le_add (div_le_div_of_nonneg_right ?_ ((r i).unit_pos _).le) le_rfl
  apply (g i).cost_skim _ _ h.pos.le fit
  have cut := (W C).sticker_thick L (a := addC (0+0) D) (t := D)
    (fun _ => by simp [addC]) i
  change Depths.D (((W C).crate.stall i).width * _) _ ≤ _ at cut
  rw [h.scale hc,one_mul] at cut
  exact (Epic.wr_D ..).ge.trans ((g i).c.wr_mono cut)

end Hearth

open Cube Base Dust Kiln

section

variable {n : ℕ} {H : Shelf} {s : ℕ} {A : Badges} {Y : Fin n → Badges}

open Finset in
private lemma hand (h : H.Square s A Y) : Hand H {s} (node A Y) Y where
  sub _ := union_subset h.ctx.sub (biUnion_subset.mpr fun i _ => (h.each i).sub)
  step u v j st := by
    refine ⟨disjoint_union_left.mpr ⟨h.disj _,disjoint_left.mpr ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      have ne : i ≠ j := by
        rintro rfl
        cases st.src.symm.trans (mem_filter.mp hi).2
      exact disjoint_left.mp (h.pairs ne) hx
    · simp [node,Base.step st,union_assoc,union_comm (Y j)]
  lag j := by rw [node_bot]; exact h.lags j
  same := h.same
  slots j := (h.each j).slots

open Finset in
private lemma cost {G : Gear} {m : Mill G.N Badge}
    (v : Fired G H.inventory m) (h : H.Square s A Y)
    {E : ℝ}
    (p : ∀ q, Wind m.b G.c.rank 1 Y q →
      ∀ k, presses G.c.counter m.b (node A Y) q k ≤ E) :
    (m.square A (univ.image Y) Y).null G.c.counter ≤ G.c.rank (m.b.v A) + E := by
  have sub : univ.image Y ⊆ H.inventory.powerset :=
    image_subset_iff.mpr fun i _ => mem_powerset.mpr (h.each i).sub
  have inj : Function.Injective Y := by
    intro i j e
    by_contra ne
    obtain ⟨x,hx⟩ := (Allowed.unary (h.each i)).ne
    exact disjoint_left.mp (h.pairs ne) hx (e ▸ hx)
  have runs := v.valid.solos_runs v.light sub inj
    (fun i => mem_image_of_mem Y (mem_univ i)) (fun _ => false)
  refine (square A Y m _ G.c runs.one).trans (add_le_add le_rfl (p _ ⟨_,runs,
    fun i => .atom ⟨v.spigot _ (h.each i).sub, one_smul ..⟩⟩ 1))

end

namespace Furnace

open CategoryTheory.Langlands

variable [Serre.Available.{0}]
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {r : Station I l y} {v : Viewport U}

variable {M : Manometer} {T : Guides} {d : ℕ} {H : Shelf} {vol : Volume}
variable {rate : I → RateCard} {O : BoxOffice C r v} {m : ∀ i, Mill (g i).N Badge}
variable (f : Furnace (g := g) M T d H vol rate O m)
include f


variable [EpisodeKit] {s : ℕ} {A : Badges}

lemma emit {j} (ha : H.Unary s A) (hj : H.Unary s j) (lag : H.Lags j A)
    (d : Disjoint A j) :
    AtMost U (fun i => (g i).c.counter.loss ((m i).emit A (A ∪ j) {j} j false) /
      (rate i).unit A) 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := f.in_sector (Allowed.unary ha)
  exact h.light (Allowed.unary ha) (Allowed.unary hj) ⟨d,rfl⟩ lag
    (fun i => (m i).solo {j} j false)
    (f.year.mono fun _ hi => hi.spigot _ hj.sub)

lemma cube [Pillar.Kit.{1}] [SemiRotorKit.{0,0}] {n} {Y : Fin n → Badges}
    (size : d < n) (h : H.Square s A Y) :
    AtMost U (fun i => ((m i).square A (Finset.univ.image Y) Y).null (g i).c.counter /
      (rate i).unit A) (vol s (Vacuum.width A)) := by
  intro ε he
  have lim := (f.rank h.ctx).eventually (ge_mem_nhds (lt_add_of_pos_right _ (half_pos he)))
  have ashes := f.ashes _ _ _ (hand h) (by simpa) 1 _ one_pos (half_pos he)
  rw [node_bot] at ashes
  filter_upwards [lim,ashes,f.year] with i hi ha v
  have pos := (rate i).unit_pos A
  apply le_trans (div_le_div_of_nonneg_right (cost v h ha) pos.le)
  rw [add_div,mul_div_cancel_right₀ _ pos.ne']
  exact (add_le_add hi le_rfl).trans_eq (by rw [add_assoc,add_halves])

end Furnace
end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
