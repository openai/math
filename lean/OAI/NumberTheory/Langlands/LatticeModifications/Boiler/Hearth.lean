module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Furnace
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Twist
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.TwineBeats
import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Cinder

/-!
# Base pricing in a sector

Here we need revenues only in the winning-wallet KS mechanism,
not uniform warming.

A spigot built via a twist of open leaves (all with the same
width) itself gets to score through every context in the sector.
This works also with deformation.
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

section

variable (H : Shelf) (Z : Finset ℕ) {b : Books g}
variable (P : Orchard σ) (x : Badges → σ → ℝ) (W : Wallet U g P.S b)
variable (L : Shelves g) (t : ℝ → ℝ) (D : ℝ) (r : I → RateCard)
local notation "ok" => Allowed H.inventory Z

/-- Core KS- and rank-related criteria in a sector. -/
structure Hearth : Prop where
  mixed : P.native.Mixable
  linear {A B} {m : ℕ} : ok A → ok B → m • A.width = B.width → x B = m • x A
  trusted : W.Trusted P L t x ok H.Lags
  free : P.Free
  meter {A} : ok A → (W A).money.unit =ᶠ[U.f] (fun i => (r i).unit A)
  scale {A} : ok A → ∀ i, ((W A).crate.stall i).width = 1
  pos : 0 < D
  width : ∀ᶠ i in U.f, D ≤ (g i).c.W
  valid : ∀ᶠ i in U.f, (b i).Valid H.inventory

end

namespace Hearth
variable {H : Shelf} {Z : Finset ℕ} {b : Books g}
variable {P : Orchard σ} {x : Badges → σ → ℝ} {W : Wallet U g P.S b}
variable {L : Shelves g} {t : ℝ → ℝ} {D : ℝ} {r : I → RateCard}
local notation "ok" => Allowed H.inventory Z


lemma allowed (hne : Z.Nonempty) {A : Badges} (sub : A ⊆ H.inventory)
    (e : A.slots = Z) : ok A := ⟨sub,by simpa [← e,Badges.slots] using hne,e⟩

private lemma leaf_slot {A B : Badges} {m : ℕ}
    (le : A ⊆ B) (bw : m • A.width = B.width) : A.slots = B.slots := by
  refine Finset.Subset.antisymm (Finset.image_subset_image le) ?_
  intro s hs
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
  have pos : 0 < B.width x.col :=
    Finset.sum_pos' (fun y _ => by unfold Badge.width; split; exact y.pos.le; exact le_rfl)
      ⟨x,hx,by simpa [Badge.width] using x.pos⟩
  by_contra h
  have z : A.width x.col = 0 := Finset.sum_eq_zero fun y hy =>
    ite_eq_right (fun e => h (Finset.mem_image.mpr ⟨_,hy,congrArg Prod.fst e⟩))
  simp [← bw,z] at pos

variable {A B C : Badges}

/-- Open-leaf menu. -/
def menu (b : Books g) (m : ℕ) (Y : Badges) : Menu b :=
  fun i A w => Fire.Open (g i).c.rank w ∧ m • Badges.width A = Y.width

def Breeze (U : UFrame I) (b : Books g) (Y : Badges) (w : Move (b.v Y)) :=
  ∃ m, 0 < m ∧ ∀ᶠ i in U.f, (b i).Twisted (menu b m Y i) m Y (w i)

variable (h : Hearth H Z P x W L t D r)
include h

lemma deep (ha : ok A) : (W A).crate.Deep D :=
  ⟨h.pos.le, h.width.mono fun i hi => by rwa [h.scale ha,one_mul]⟩

lemma live (ha : ok A) : P.Live (x A) 0 :=
  h.free.live (h.trusted.promising ha).wide

lemma rank (ha : ok A) :
    Tendsto (fun i => (g i).c.rank ((b i).v A) / (r i).unit A) U.f
      (𝓝 (P.gross (x A))) := by
  refine ((h.trusted.promising ha).fiscal.rank_limit h.pos (h.deep ha)).congr' ?_
  filter_upwards [h.meter ha] with i hi
  change ((W A).crate.stall i).width * _ = _ at hi
  rw [← hi,h.scale ha,one_mul]

lemma toys : Wallet.Playground U b ok H.Lags where
  ok_cat {A B C} m ha hb := ⟨by rw [← m.eq]; exact Finset.union_subset ha.sub hb.sub,
    ha.ne.mono m.left, by rw [Fire.slots_total m,ha.slots,hb.slots,Finset.union_idempotent]⟩
  lag_mono _ _ _ _ le₁ le₂ l y hy := by
    obtain ⟨z,hz,q⟩ := l y (le₂ hy)
    exact ⟨z,le₁ hz,q⟩
  valid ha := h.valid.mono fun _ v => ⟨_,ha.sub,v⟩

lemma room (ha : ok A) {a} (v : P.Valid a) (b : P.Below D a) :
    (W A).crate.Room a := by
  obtain ⟨_,i,s⟩ := b
  exact ⟨v.nonneg h.trusted.weather.debit,D,h.deep ha,
    fun x => (s x).trans (WithTop.coe_lt_coe.mp i).le⟩

section

variable [EpisodeKit]

private lemma leaf {m : ℕ} (hb : ok B) (le : A ⊆ B)
    (w : Move (b.v A)) (hw : ∀ᶠ i in U.f, menu b m B i A (w i)) :
    ok A ∧ x B = m • x A ∧ (W A).Authorized P L (x A) 0 w := by
  obtain ⟨_, -, bw⟩ := hw.exists
  have ha : ok A := allowed (by rw [← hb.slots]; exact hb.ne.image _) (le.trans hb.sub)
    ((leaf_slot le bw).trans hb.slots)
  exact ⟨ha, h.linear ha hb bw, (h.trusted.securities ha).top (fun i => tUnit (g i).N) w
    (hw.mono fun i hi => hi.1.tenant (L i))⟩

lemma hero {w} (hb : ok B) (hw : Breeze U b B w) :
    W.Hero P x ok H.Lags B 0 w := by
  obtain ⟨m,-,hw⟩ := hw
  rw [← smul_zero m]
  apply h.trusted.twist h.toys hw
  intro A le v hv
  obtain ⟨ha,-,auth⟩ := h.leaf hb le v hv
  exact h.trusted.hero ha (h.live ha) auth

lemma raise {w} (hb : ok B) (hw : Breeze U b B w)
    {a} (al : P.Live (x B) a) (ab : P.Below D a) :
    W.Outbids P x ok H.Lags (fun i _ => (g i).c.Beats) B a w := by
  obtain ⟨m,mp,hw⟩ := hw
  have mp' : (0:ℝ) < m := by exact_mod_cast mp
  have i := inv_pos.mpr mp'
  have eq : a = m • ((m:ℝ)⁻¹ • a) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ mp'.ne']
  rw [eq]
  refine h.trusted.outbids h.toys (fun _ _ _ _ _ _ _ _ _ u v =>
    Palet.Beats.twine _ u v) hw ?_
  intro A le v hv
  obtain ⟨ha,e,auth⟩ := h.leaf hb le v hv
  have live := al.smul h.trusted.weather.sound i
  rw [e,← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ mp'.ne'] at live
  have below : P.Below D ((m:ℝ)⁻¹ • a) := ab.mono fun s =>
    mul_le_of_le_one_left (al.valid.nonneg h.trusted.weather.debit s)
      (inv_le_one_of_one_le₀ (show (1:ℝ) ≤ (m:ℝ) by exact_mod_cast (show 1 ≤ m from mp)))
  obtain ⟨_,beats,auth'⟩ := (h.trusted.securities ha).raise auth
    (live.valid.nonneg h.trusted.weather.debit) (h.room ha live.valid below)
  exact ⟨_,beats,h.trusted.hero ha live auth'⟩

end


lemma full (ha : ok A) {a} (tick : P.Tick D (x A) a) :
    (W A).Full a ((W A).sticker L a) :=
  Register.Printable.full (h.trusted.promising ha).printable
    (h.room ha tick.valid tick.below)

lemma earn (ha : ok A) (hc : ok C) (m : CatWords A B C) (l : H.Lags B A)
    {w} {e : P.Note} (good : W.Hero P x ok H.Lags B e.a w)
    {c} (p : Par c (W A).money) :
    Pillar.Earn (studios g) (yard P D) c w (b.mul A B C)
      (x A) (x C) ((W A).sticker L) ((W C).sticker L) e where
  carry a d l' ta td := by
    change P.Fee at a d
    have eq : d = a + e.a := sub_eq_iff_eq_add'.mp l'.2
    subst d
    change P.Tick D _ _ at ta td
    exact ((good.profit ha hc m l).carry ta.valid (h.room hc td.valid td.below)
      (h.full ha ta) (h.full hc td)).congr' (p.mono fun i hi => by rw [← hi]; rfl)
  mono a d q l' hp u v := by
    change P.Fee at a d
    have eq : d = a + e.a := sub_eq_iff_eq_add'.mp l'.2
    subst d
    have ta : P.Tick D _ _ := u.tick
    have td : P.Tick D _ _ := v.tick'
    intro ε he
    filter_upwards [p,(good.profit ha hc m l).mono ta.valid hp (h.room hc td.valid td.below)
      (h.full ha ta) (h.full hc td) ε he] with i hi hz
    rw [hi]
    exact hz

end Hearth
end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
