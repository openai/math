module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Hearth
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Cinder
import OAI.NumberTheory.Langlands.LatticeModifications.Carbonization

/-!
# Hearth sessions

The KS tile and episode.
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

namespace Hearth

open Cube Fire

variable {n : ℕ}

private def tile (P : Orchard σ) (x : Badges → σ → ℝ)
    (D : ℝ) (A : Vtx n → Badges) (Y : Fin n → Badges) :
    Pillar.Tile (yard P D) n where
  W := D / 2
  lo := 0
  z s := x (A s)
  a _ := 0
  axis j := some (show P.Note from ⟨x (Y j),0⟩)

private lemma tile_ext {F : Pillar.Yard} {T V : Pillar.Tile F n} :
    T.W = V.W → T.lo = V.lo → T.z = V.z → T.a = V.a → T.axis = V.axis → T = V := by
  cases T; cases V; simp; exact fun a b c d e => ⟨a,b,c,d,e⟩

variable {H : Shelf} {Z : Finset ℕ} {b : Books g}
variable {P : Orchard σ} {x : Badges → σ → ℝ} {W : Wallet U g P.S b}
variable {L : Shelves g} {t : ℝ → ℝ} {D : ℝ} {r : I → RateCard}
local notation "ok" => Allowed H.inventory Z


section

variable {A : Vtx n → Badges} {Y : Fin n → Badges}

private def group (W : Wallet U g P.S b) (L : Shelves g)
    (w : ∀ j, Move (b.v (Y j))) : Pillar.Session (studios g) (tile P x D A Y) where
  P j := b.v (Y j)
  X s := b.v (A s)
  S s := (W (A s)).sticker L
  x := w
  f s t j _ := b.mul (A s) (Y j) (A t)

variable (h : Hearth H Z P x W L t D r)
variable (hand : Hand H Z A Y)
variable (ctx : ∀ s, Allowed H.inventory Z (A s)) (ax : ∀ j, Allowed H.inventory Z (Y j))
include h hand ctx ax

private lemma pairable (size : P.dim < n) :
    (tile P x D A Y).Pairable := by
  let j : Fin n := ⟨0,(Nat.zero_le _).trans_lt size⟩
  let e : P.Note := ⟨x (Y j),0⟩
  have fe (k : ℕ) : (0 : P.Fee) + k • P.native.pull e.a = 0 :=
    show 0 + k • (0 : P.Fee) = _ by simp
  have same (i) : x (Y i) = x (Y j) := by
    simpa using h.linear (m := 1) (ax j) (ax i) (by rw [one_smul]; exact hand.same ..)
  have eq : tile P x D A Y =
      P.native.full D D n (D/2) (x (A ⊥)) 0 e := by
    refine tile_ext rfl rfl (funext ?_) (funext fun s => (fe (level s)).symm) ?_
    · change ∀ s, x (A s) = x (A ⊥) + level s • x (Y j)
      apply Fire.step_induction
      · simp [level,show (⊥ : Vtx n) = fun _ => false from rfl]
      · intro s t i w ih
        rw [h.trusted.add (ctx s) (ax i) (ctx t) (hand.step _ _ _ w),
          ih, same i,w.edge.level,succ_nsmul,add_assoc]
    · funext i
      change some (show P.Note from ⟨x (Y i),0⟩) = some e
      rw [same i]
  rw [eq]
  refine h.mixed.pairable (half_pos h.pos) size (h.live (ctx _)) ⟨h.live (ax _),
    0, WithTop.coe_lt_coe.mpr h.pos, fun _ => le_rfl⟩ ?_
  intro k _
  rw [fe]
  exact ⟨D/2, WithTop.coe_lt_coe.mpr (half_lt_self h.pos),fun _ => (zero_add _).le⟩

variable {w : ∀ j, Move (b.v (Y j))}
local notation "R" => group (A := A) (x := x) (D := D) W L w
local notation "cash" => Register.money (W (A ⊥))

private lemma par (s) : Par cash (W (A s)).money :=
  step_induction (fun s => Par cash (W (A s)).money) (EventuallyEq.refl _ _) (fun s t j st ih =>
    ih.trans (h.trusted.par (ctx _) (ax _) (ctx _) (hand.step s t j st)
      (hand.lag_all j s))) s

private lemma ready [EpisodeKit] (size : P.dim < n)
    (hw : ∀ j, Breeze U b (Y j) (w j)) : (R).Ready cash := by
  have good (j) := h.hero (ax j) (hw j)
  have paid (j v) (e : P.Note)
      (hv : W.Hero P x ok H.Lags (Y j) e.a v) :
      (R).Job cash j v (some e) :=
    fun s _ st _ => h.earn (ctx s) (ctx _) (hand.step _ _ _ st)
      (hand.lag_all j s) hv (h.par hand ctx ax s)
  refine ⟨h.pairable hand ctx ax size,
    fun s _ => (h.trusted.securities (ctx s)).shelved cash D
      (h.par hand ctx ax s) (h.deep (ctx s)),
    fun j => (good j).rank, fun j => paid j _ _ (good j), ?_⟩
  rintro j (_|e) higher
  · cases higher
  change P.Note at e
  change P.Up D ⟨x (Y j),0⟩ e at higher
  have eq : e.x = x (Y j) := higher.x
  have live : P.Live (x (Y j)) e.a := by rw [← eq]; exact higher.plays.live
  obtain ⟨v,beat,hv⟩ := h.raise (ax j) (hw j) live higher.plays.below
  exact ⟨v,beat,paid j v e hv⟩

private lemma dry : (R).Dry cash where
  low := rfl
  width := half_pos h.pos
  mass s := (h.rank (ctx s)).congr' <| ((h.par hand ctx ax s).trans
    (h.meter (ctx s))).mono fun i hi => by dsimp only at hi; rw [← hi]; rfl
  thick := by
    filter_upwards [h.width] with i hi
    refine ⟨(half_lt_self h.pos).le.trans hi, ?_⟩
    intro s
    have k := (W (A s)).sticker_thick L (a := addC 0 (D/2)) (t := D/2)
      (fun _ => (zero_add _).le) i
    change Depths.D (((W (A s)).crate.stall i).width * (D/2)) _ ≤ _ at k
    rw [h.scale (ctx s),one_mul] at k
    exact k

private lemma high [EpisodeKit] [Pillar.Kit.{1}] (size : P.dim < n)
    (hw : ∀ j, Breeze U b (Y j) (w j))
    (p : ∀ i, Mirror.Mixer fun j => (b i).v (Y j))
    (run : ∀ᶠ i in U.f, (p i).Runs (g i).c.rank (fun j => w j i))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ k,
      presses (g i).c.counter (b i) A (p i) k ≤ ε * (r i).unit (A ⊥) := by
  have won := Pillar.Kit.won (h.ready hand ctx ax size hw)
  filter_upwards [won.ash (h.dry hand ctx ax) p run he,h.meter (ctx ⊥)] with i hi e
  rw [← e]
  exact hi

end

theorem burns [EpisodeKit] [Pillar.Kit.{1}]
    (h : Hearth H Z P x W L t D r)
    {A : Vtx n → Badges} {Y : Fin n → Badges}
    (hand : Hand H Z A Y) (size : P.dim < n)
    (ne : Z.Nonempty) (slots : ∀ s, (A s).slots = Z)
    {m : ℕ} (mp : 0 < m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ p, Wind (b i) (g i).c.rank m Y p →
      ∀ k, presses (g i).c.counter (b i) A p k ≤ ε * (r i).unit (A ⊥) := by
  have ctx s : ok (A s) := allowed ne (hand.sub _) (slots _)
  have ax j : ok (Y j) := allowed ne (hand.axis _) (hand.slots _)
  let : ∀ i, Nonempty (Mirror.Mixer fun j => (b i).v (Y j)) :=
    fun i => ⟨⟨tUnit (g i).N,fun _ => 0⟩⟩
  let : ∀ i, Nonempty (∀ j, Spigot ((b i).v (Y j))) :=
    fun i => ⟨fun _ => ⟨tUnit (g i).N,0⟩⟩
  apply U.eventually_forall.mpr
  intro p
  by_cases hw : ∀ᶠ i in U.f, Wind (b i) (g i).c.rank m Y (p i)
  · obtain ⟨w,hw⟩ := U.eventually_exists.mp hw
    have bz j : Breeze U b (Y j) (fun i => w i j) :=
      ⟨m,mp,hw.mono fun _ hi => hi.2 j⟩
    filter_upwards [h.high hand ctx ax size bz p (hw.mono fun _ hi => hi.1) he]
      with _ hi using fun _ => hi
  · filter_upwards [Ultrafilter.eventually_not.mpr hw] with _ hi using
      fun e => (hi e).elim

end Hearth


namespace Allowed

variable {H : Shelf} {A : Badges}

lemma unary {s} (h : H.Unary s A) : Allowed H.inventory {s} A :=
  Hearth.allowed (by simp) h.sub h.slots

lemma multi (h : H.Multi A) : Allowed H.inventory H.active.slots A :=
  Hearth.allowed (h.nonempty.image _) h.sub h.slots

lemma used (h : Kiln.Used H A) : Allowed H.inventory A.slots A := by
  rcases h with ⟨s,h⟩|h
  · rw [h.slots]
    exact unary h
  · rw [h.slots]
    exact multi h

end Allowed

namespace Furnace

open CategoryTheory.Langlands

open Dust Kiln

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

lemma in_sector {A Z} (ok : Allowed H.inventory Z A) :
    ∃ (σ : Type) (P : Orchard σ) (x : Badges → σ → ℝ)
      (W : Wallet U g P.S (fun i => (m i).b)) (pic : O.Still P.S),
      Sector M T d H vol rate O Z P x W pic ∧
        ∃ L t D, Hearth H Z P x W L t D rate := by
  obtain ⟨σ,P,x,W,pic,sec⟩ := f.sector Z
    (by rw [← ok.slots]; exact Finset.image_subset_image ok.sub)
    (by rw [← ok.slots]; exact ok.ne.image _)
  obtain ⟨L,t,h⟩ := sec.trusted
  obtain ⟨D,hD,w⟩ := f.width
  exact ⟨σ,P,x,W,pic,sec,L,t,D,sec.fits.mixable,
    fun a b e => sec.fits.linear _ _ _ a b e.symm,h,sec.fits.free,
    sec.meter,sec.broadcast.some.scale _,hD,w,f.year.mono fun _ hi => hi.valid.book⟩

lemma rank {s A} (ha : H.Unary s A) :
    Tendsto (fun i => (g i).c.rank ((m i).b.v A) / (rate i).unit A) U.f
      (𝓝 (vol s (Vacuum.width A))) := by
  obtain ⟨_,_,_,_,_,sec,_,_,_,h⟩ := f.in_sector (Allowed.unary ha)
  rw [← sec.fits.unary rfl _ ha]
  exact h.rank (Allowed.unary ha)

lemma bound {R A} (hr : 0 < R) (ha : Used H A) (b : UpTo R A) :
    ∀ᶠ i in U.f, (g i).c.rank ((m i).b.v A) / (rate i).unit A ≤ M.ceiling R + 1 := by
  have ok := Allowed.used ha
  obtain ⟨_,_,_,_,_,sec,_,_,_,h⟩ := f.in_sector ok
  exact (h.rank ok).eventually (ge_mem_nhds
    ((sec.fits.bound hr _ ok b).trans_lt (lt_add_one _)))

theorem empty_rank :
    ∀ᶠ i in U.f, (g i).c.rank ((m i).b.v ∅) = (rate i).unit ∅ := by
  filter_upwards [f.year] with i hi
  refine ((g i).c.isRank.iso hi.valid.book.unit_iso.iso).symm.trans
    ((g i).c.unit_rank.trans ?_)
  simp [RateCard.unit,Badges.slots]

theorem bounded (A) (ha : A ⊆ H.inventory) :
    ∃ K, 0 < K ∧
      ∀ᶠ i in U.f, (g i).c.rank ((m i).b.v A) ≤ K * (rate i).unit A := by
  rcases A.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1,one_pos,f.empty_rank.mono fun i hi => by rw [one_mul,hi]⟩
  have ok : Allowed H.inventory (Badges.slots A) A := ⟨ha,ne,rfl⟩
  obtain ⟨_,P,x,_,_,_,_,_,_,h⟩ := f.in_sector ok
  obtain ⟨K,hK⟩ := exists_gt (max 0 (P.gross (x A)))
  obtain ⟨k,k'⟩ := max_lt_iff.mp hK
  exact ⟨K,k, ((h.rank ok).eventually (ge_mem_nhds k')).mono fun i hi =>
    (div_le_iff₀ ((rate i).unit_pos _)).mp hi⟩

theorem ashes [EpisodeKit] [Pillar.Kit.{1}] [SemiRotorKit.{0,0}] :
    Fire.Ashes U H d rate (fun i => (g i).c.counter) (fun i => (m i).b) := by
  apply Fire.ashes f.year f.bounded
  intro n Z A Y hand size ne slots k ε hk he
  obtain ⟨_,_,_,_,_,s,_,_,_,h⟩ := f.in_sector (Hearth.allowed ne (hand.sub ⊥) (slots _))
  exact h.burns hand (s.fits.dim.trans_lt size) ne slots hk he

end Furnace
end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
