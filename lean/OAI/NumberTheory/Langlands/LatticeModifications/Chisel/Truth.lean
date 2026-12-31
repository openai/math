module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Gales
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Listen

/-!
# The single-slot fits are priced
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chisel
open FieldSetup FieldSetup.Scope.Quake Filter _root_.Topology Gale
set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type u} {U : UFrame I}
  {r : Station I l y} {A : Badges}

lemma Bid.congr {k : ℕ} {v : I → Venue l y} {f g : Prices v k}
    {R : ∀ i, Set ((v i).quake k).Pair} {δ : ℝ × I → ℝ}
    (hm : ∀ᶠ t in (mist U).f, ∀ x ∈ R (Prod.snd t), f t x ∈ Set.Icc (g t x) (g t x + δ t))
    (hd : Tendsto δ (mist U).f (𝓝 0)) {h} :
    Bid U f R h ↔ Bid U g R h := by
  constructor
  · intro hf b hb
    obtain ⟨r,hr,hr'⟩ := exists_between hb
    filter_upwards [hf r hr',hm,hd.eventually (ge_mem_nhds (sub_pos.mpr hr))] with t hf hm hd x hx
    exact le_of_add_le_add_right
      ((le_sub_comm.mp hd |> le_sub_iff_add_le.mp).trans ((hf x hx).trans (hm x hx).2))
  · intro hg b hb
    filter_upwards [hg b hb,hm] with t hg hm x hx
    exact (hg x hx).trans (hm x hx).1

open scoped Ac

variable [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {k : ℕ} {X : Plinth r.v k}
  (e : Capsule C (r.poses A)) (v : Viewport U) (T : ∀ i, Sb (e.bus v i))
  (w : Station.ArchFiber S I) (hs : A.slots = {k}) {H : ℝ}

private def listen (H : ℝ) : Prices r.v k :=
  fun t x => e.scan t.2 (v.W t.2) (v.width t.2 * H) t.1 (T t.2) ((paint w hs t.2).pose x) / v.width t.2

private lemma listens (hv : e.Valid U) (hH : 0 < H) {β R}
    (hr : Permit U X β R) {h : ℝ} (hh : h ∈ Set.Icc 0 H) :
    (e.book hv v).Fits T (w.restrict r A k R) h ↔
    Bid U (listen e v T w hs H) R h := by
  rw [e.fits_scan v hv hH drizzle.f drizzle_le T _ hh]
  simp only [hr.paint_iff w hs]
  exact Iff.rfl


variable [Wall.MatchAPI] {e}
  {a : Arrays S A.slots}
  (lift : Slope.LiftLaw) (h : r.Climate U A e (r.Court A) a)
  (hn : ∀ s, Neutral l.perm ((y k).profile s).word)
  (hq : ∀ᶠ i in U.f, Sound ((r.v i).quake k) (r.v0.quake k).toll)

include lift h hn hq

private lemma advise (hH : 0 < H) (N : ℕ) (hw : ∀ᶠ i in U.f, (paint w hs i).Level N)
    (X : Plinth r.v k) :
    ∃ f : Prices r.v k, ∀ᶠ t in (mist U).f,
      Priced X.reading (r.v0.quake k).toll (f t) ∧
      ∀ x, Cool x N → f t x ∈ Set.Icc (listen e v T w hs H t x)
        (listen e v T w hs H t x + 2 * t.1 * H) := by
  refine ((mist U).eventually_exists (P:=fun t f =>
      Priced X.reading (r.v0.quake k).toll f ∧
      ∀ x, Cool x N → f x ∈ Set.Icc (listen e v T w hs H t x)
        (listen e v T w hs H t x + 2 * t.1 * H))).mp ?_
  rw [mist, UFrame.eventually_prod]
  have ha := drizzle_le (Ioc_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num))
  filter_upwards [ha] with α ha
  filter_upwards [hw,hq,h N α ha.1 0 α ha,v.wide H] with i hw hq hi hi'
  have pos := mul_pos (v.width_pos i) hH
  obtain ⟨g⟩ := hi _ pos 0 (by simp) (v.W i) hi' (T i)
  unfold listen
  exact existence (rain:=e.scan i (v.W i) (v.width i * H) α (T i))
    (paint w hs i) hn lift hw (v.width_pos i)
    (fun _ => (e.scan_mem pos.le hi' ha.1).1) X.reading hq g

lemma advised (hx : X.Good U (r.v0.tariff k)) {β}
    (hb : ∀ᶠ i in U.f, 0 < β i) {D}
    (hd : r.FiberTest U A e k X D) :
    Advised U X β (r.v0.quake k).toll D := by
  obtain ⟨hs,hv,v,T,w,hw,rfl⟩ := hd
  obtain ⟨N,hN,hc⟩ := permit_cool w hs hx hb hq hw
  intro H'
  obtain ⟨H,hH,hH'⟩ : ∃ H, 0 < H ∧ H' ≤ H :=
    ⟨max 1 H',(lt_max_of_lt_left zero_lt_one), le_max_right ..⟩
  obtain ⟨f,hf⟩ := advise v T w hs lift h hn hq hH N hN X
  refine ⟨f, hf.mono fun _ ht => ht.1, ?_⟩
  intro R hr b hb
  rcases le_total b 0 with hb0|hb0
  · refine iff_of_true (?_) (fun d hd => ?_)
    · apply SaleBook.fits_free; exact hb0
    · filter_upwards [hf] with t ht x hx using hd.le.trans (hb0.trans (ht.1.nonneg x))
  rw [listens e v T w hs hv hH hr ⟨hb0,hb.trans hH'⟩]
  symm
  refine Bid.congr (δ:=fun t => 2 * t.1 * H) ?_ ?_
  · filter_upwards [hf,mist_snd.eventually (hc R hr)] with t ht hc x hx
    exact ht.2 x (hc x hx)
  · have ht : Tendsto Prod.fst (mist U).f (𝓝 0) :=
      (drizzle.prodFst U).tendsto.mono_right (drizzle_le.trans nhdsWithin_le_nhds)
    simpa using (ht.const_mul 2).mul_const H

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
