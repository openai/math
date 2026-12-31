module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Turn
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.API
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WindowOps

/-!
# Sweep site: heading and safety
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
open scoped _root_.OAI.Analysis.Langlands
open ArithmeticGeometry.Langlands.Pack Logic.Langlands.Pulse Real

variable [Scope] {M : Mission}

structure Site (T : ∀ [Tick], ℝ) (a : ∀ [Tick], Pad ℝ)
    (L : ∀ [Tick], Stage M) (P : ∀ [Tick], ℝ) (n : ∀ [Tick], ℕ) : Prop where
  test : Tested uf (fun x => @T ⟨x⟩) (fun x => @a ⟨x⟩)
  world : World L P
  prec : Often (a.depth ≤ P)
  grid : Often (a.depth ≤ log n ∧ log n ≤ a.depth + 1)

namespace Site

open Analysis.Langlands

variable {T : ∀ [Tick], ℝ} {a : ∀ [Tick], Pad ℝ} {L : ∀ [Tick], Stage M}
  {P : ∀ [Tick], ℝ} {n : ∀ [Tick], ℕ} (s : Site T a L P n)
include s

lemma big : Huge (glim T) := s.test.big

lemma valid : Often a.Valid := s.test.valid

lemma good : Often (∀ p ∈ band (T/2) (2*T), M.good p) := by
  let f (p : Nat.Primes) := log p.val
  obtain ⟨B,hB⟩ := (s.world.good.image f).bddAbove
  pulse [(limited_std (B*2)).lt s.big] with hb
  intro p hp
  by_contra e
  have : log p.val ≤ B := hB (Set.mem_image_of_mem f e)
  linarith [show T/2 ≤ log p.val from (mem_band.mp hp).1]

lemma slack (c d : ℝ) : Often (c+d*T ≤ load a) := by
  have m : glim T ≺ₙ glim a.margin := s.test.margin
  have pos : 0 < glim a.margin := by pulse [s.valid]; exact Pad.Valid.margin
  have i := (limited_std (64*c)).trans_lt (s.big.2.trans m)
  have j := (limited_std (64*d)).mul_ltO m
  pulse [i.lt pos.le,j.lt pos.le] with f g
  unfold load; linarith

lemma safe : Often (Safe a M.r n) := by
  pulse [s.valid,s.slack 1 0,s.slack M.r 0,s.grid] with v t h g
  exact ⟨v,by linarith,by linarith [add_one_le_exp (load a)],g.1⟩

variable [Clock]

lemma ground : Sweep.Ground T (M.value M.d) L.toMill where
  works := s.world.works
  threshold := by
    pulse [((limited_std 2).mul s.world.threshold).lt s.big] with t
    linarith
  good := by
    pulse [s.good,s.world.valid] with g v
    intro p hp
    exact ⟨v.good p (g p hp),fun e => by simpa using v.plus Nat.zero_lt_one e⟩
  bench hb := ⟨s.world.bench hb.toWindow _,s.world.bench hb.toWindow _⟩

variable {b c : ∀ [Tick], Band}

lemma light (h : Docked (2*T) b) :
    Often (M.load M.d b ≤ load a) := by
  pulse [h.load M M.d, s.slack (M.constant M.d) (M.d*2)] with f g
  rw [mul_assoc] at g
  exact f.trans g

lemma heading (h : Docked (2*T) b) (side : Side) :
    Often (∀ i j, |L.dir side b M.d i j| ≤ exp (load a)) := by
  pulse [s.world.valid,h.good,s.light h] with v g t
  exact fun i j => (v.dir_le side M.d g i j).trans (exp_le_exp.mpr t)

lemma rays (hb : Docked (2*T) b) (hc : Docked (2*T) c) {p : ∀ [Tick], Nat.Primes}
    (hz : Often (p ∈ band (T/2) (2*T))) :
    Often (∀ i j, 0 < (shot .low p).area ((L.pix .low b).shape i) ((L.pix .high c).shape j) →
      |L.dir .high c M.d j ⬝ᵥ L.dir .low b M.d i - M.value M.d p 1| ≤
      exp (2*load a - a.depth)) := by
  pulse [s.world.valid,s.world.works,s.good,hz,hb.good,hc.good,
    s.light hb,s.light hc,s.prec] with v w g z gb gc tb tc d
  intro i j ha
  exact (v.dir_dot w M.d (g p z) Nat.zero_lt_one gb gc ha).trans
    (exp_le_exp.mpr (by linarith))

end Site
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
