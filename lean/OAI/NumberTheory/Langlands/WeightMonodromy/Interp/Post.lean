module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Light
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Postage.Postal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelHit

/-! Badge comparison via three auxiliary reels. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open Analysis.Langlands ArithmeticGeometry.Langlands

open GaloisReciprocity Tiles Logic.Langlands.Pulse Real

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {X : Input p} {K : ℝ} {d : ℕ}

def returned (r : Badge X) (c : Cartridge X r.m) (o : Stops) (q : Shot) :=
  hit q ((ray r c .low (o.left (delay q)) X.live).flag c.C)
    ((ray r c .high o.right X.live).flag c.C)

/-- A large-hit fiber at slope `a`. -/
def Echo (r : Badge X) (a : ℤ_[p]) (x : ℝ) : Prop :=
  ∃ z t, exp (r.weight-x) ≤
    (r.tile.hits (PadicInt.toZModPow r.m a) z t).ncard

structure Endpoint (X : Input p) (q : Shot) : Prop where
  side : q.start = .low
  good : q.p ∈ X.good
  power : 0 < q.j

section
variable {r : Badge X} {c : Cartridge X r.m} (h : c.Valid X.q K d)
    {o : Stops} {q : Shot}
include h

lemma Endpoint.valid (e : Endpoint X q) : q.Valid c.L.K :=
  ⟨(h.good q.p).mpr e.good,e.power⟩

lemma Cartridge.Valid.pass : (c.L.K.frob q.p)^q.j ∈ c.L.D.H := by
  rw [h.all]; exact trivial

lemma echo_of_return [EN.InformationBoundResults] (e : Endpoint X q)
    (ho : o.Valid) :
    Echo r (X.a q.p q.j) (max (3 - returned r c o q) 0 * r.weight) := by
  have low := ho.left (delay q)
  have high := o.right_good
  have v := e.valid h
  have on : q.On ((o.left (delay q)).shape c.L.D .low) (o.right.shape c.L.D .high) :=
    ⟨v, low.short .., high.short ..⟩
  have area : 0 < q.area ((o.left (delay q)).shape c.L.D .low) (o.right.shape c.L.D .high) := by
    have tot := (h.works.law.matched _ low high v e.side h.pass rfl).total
    have gap : Band.gap .low (o.left (delay q)) o.right = delay q := by
      simp [Band.gap, Stops.left, Stops.right]
    rw [gap, sub_self, abs_zero, zero_div, sub_zero, Fintype.sum_unique,
      le_div_iff₀ ((zero_lt_one.trans_le ho.size).trans_le (ho.den _ _ rfl)), one_mul] at tot
    exact ((zero_lt_one.trans_le ho.size).trans_le (ho.den _ _ rfl)).trans_le tot
  obtain ⟨i,j,pos,ge⟩ := exists_ge_hit_paint h.works on area (c.pix _ _) (c.pix _ _)
    ((ray r c .low _ X.live).tag c.C) ((ray r c .high _ X.live).tag c.C)
  erw [ray_signal, Cartridge.direction, X.mode_live, Cartridge.direction, X.mode_live] at ge
  unfold Echo
  rw [←h.line_pair low high e.side e.good pos]
  apply r.detect h.climate
  apply le_trans _ ge
  rw [mul_div_cancel_right₀ _ r.weight_pos.ne']
  change _ ≤ returned r c o q
  exact sub_le_comm.mp (le_max_left ..)

end

variable [Scope] [Clock] {r : ∀ [Tick], Badge X} {c : ∀ [Tick], Cartridge X r.m}

lemma Rackup.send [CornerAPI] [EN.PredictionResults]
    (h : Rackup K d r c) (pr : Pressure)
    {o : ∀ [Tick], Stops} {q : ∀ [Tick], Shot}
    {T : ∀ [Tick], ℝ} {E : ∀ [Tick], Finset Nat.Primes}
    (post : Postage c.L o T E)
    (w : Moderate rate (glim o.w⁻¹))
    (dust : ∀ k : ∀ [Tick], Nat.Primes, Often (k ∈ Pack.source T \ E) →
      Dust r (PadicInt.toZModPow r.m (X.a k 1)))
    (e : Often (Endpoint X q)) (lo : Often (0 ≤ delay q)) (hi : Often (delay q ≤ T)) :
    ink 3 ≤ ink (returned r c o q) := by
  obtain ⟨bot,g⟩ := pr _ h.works
  have bl : Bench c.L .low (o.left (delay q)) :=
    h.bench _ (by pulse [post.loaded.valid] with v; exact v.left _)
      (limited_std ((1/10 : ℝ)⁻¹)).moderate
  have br : Bench c.L .high o.right :=
    h.bench _ (by pulse; exact o.right_good) (limited_std ((1/10 : ℝ)⁻¹)).moderate
  have xl : Stroke.Lit c.C (ray r c .low (o.left (delay q)) X.live) :=
    ⟨bl,(h.stroke bl X.live).cheap⟩
  have yr : Stroke.Lit c.C (ray r c .high o.right X.live) :=
    ⟨br,(h.stroke br X.live).cheap⟩
  rw [show ink 3 = ink (ray r c .high o.right X.live).level by simp only [ray_high]]
  refine Postage.deliver (J := X.Axis) h.works h.climate drum_good (d := q) post lo hi ?_ ?_ ?_
    (by pulse; rfl) xl (by pulse; exact r.kept _ _ _) yr ?_
  · pulse [e] with e; exact e.side
  · pulse [e,h.ok] with e a; exact e.valid a
  · pulse [h.ok] with a; exact a.pass
  intro a b _ _
  have low : Journey c.L .low (o.low a) :=
    h.journey _ (by pulse [post.loaded.valid] with v; exact v.low _) w
  have high : Journey c.L .high (o.high b) :=
    h.journey _ (by pulse [post.loaded.valid] with v; exact v.high _) w
  have shim : Journey c.L .high o.shim :=
    h.journey _ (by pulse [post.loaded.valid] with v; exact v.shim) w
  refine ⟨launch r c bot .low (o.low a), launch r c bot .high (o.high b),
    launch r c bot .high o.shim,
    (by intro; rfl), (by intro; rfl), (by intro; rfl),
    h.framed g low, h.framed g high, h.framed g shim, ?_⟩
  intro k hk
  have good : Often (k ∈ X.good) := by
    pulse [hk,h.ok,post.good] with mem hc g'
    exact (hc.good k).mp (g' k (Finset.mem_sdiff.mp mem).1)
  exact ⟨fun i j => h.ray_edge good (dust k hk) (low.row i).good (high.row j).good,
    fun i j => h.ray_edge good (dust k hk) (low.row i).good (shim.row j).good,
    fun i u => h.ray_edge good (dust k hk) (low.row i).good br.good u _,
    fun j => h.ray_edge good (dust k hk) bl.good (high.row j).good _⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
