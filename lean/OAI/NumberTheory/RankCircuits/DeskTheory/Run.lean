module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Blend
public import OAI.NumberTheory.RankCircuits.DeskTheory.Liquidity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

namespace Reel

variable {x : Reel C Ω α} {y : Reel C Ω' β} {h : ℝ}

lemma Anchor.prod (hx : x.Anchor h) (hy : y.Anchor h) : (x.prod y).Anchor h := by
  filter_upwards [hx,hy] with s a b
  exact (a.pull Prod.fst).add.pair (b.pull Prod.snd).add_left

lemma Iso.anchor {e E} (i : x.Iso y e E) (hy : y.Anchor h) : x.Anchor h := by
  filter_upwards [hy] with s b
  rw [i.shot]
  apply (b.pull E).mono
  rw [← i.port]
  exact fun _ _ a => e.injective a

lemma Anchor.pi {I : Type} [Fintype I] {Ω α : I → Type} {x : ∀ i, Reel C (Ω i) (α i)}
    (hx : ∀ i, (x i).Anchor h) : (pi x).Anchor h := by
  filter_upwards [eventually_all.mpr hx] with s a
  rw [pi_cfg]
  exact RD.tuple (fun i => RD.of_sum (Finset.mem_univ i) ((a i).pull (proj i)))

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

lemma Ready.anchor (hx : x.Ready) (a : h ≤ 0) : x.Anchor h :=
  hx.behind.recover hx.ported a

lemma Ready.anchor_start (hx : x.Ready) {s : ℝ} (a : h ≤ s) :
    (x.placeAt s).Anchor h := by
  filter_upwards [hx.anchor (sub_nonpos.mpr a)] with d b
  have g := b.shift s
  rw [Scene.shift_core,sub_add_cancel] at g
  exact g

lemma Anchor.free (a : x.Anchor h) (hx : x.Roll)
    (v : Flavor K) {T : Config S K α} (hT : T.Good) :
    x.price v (send h id + T) = x.price v T := by
  rw [add_comm]
  exact hx.record_free v hT (a.mono fun _ g => g.add)

/-- Mounted at any sufficiently low anchor. -/
structure Run (x : Reel C Ω α) : Prop extends Roll x where
  anchors : ∀ᶠ h in atBot, x.Anchor h

lemma Ready.run (hx : x.Ready) : x.Run :=
  ⟨hx.roll,(eventually_le_atBot 0).mono fun _ => hx.anchor⟩

lemma Ready.run_start (hx : x.Ready) (s : ℝ) : (x.placeAt s).Run :=
  ⟨hx.roll.placeAt s,(eventually_le_atBot s).mono fun _ => hx.anchor_start⟩

lemma Iso.run {e E} (i : x.Iso y e E) (hy : y.Run) : x.Run :=
  ⟨i.roll hy.toRoll, hy.anchors.mono fun _ => i.anchor⟩

lemma Run.prod (hx : x.Run) (hy : y.Run) : (x.prod y).Run :=
  ⟨hx.toRoll.prod hy.toRoll,(hx.anchors.and hy.anchors).mono fun _ g => g.1.prod g.2⟩

lemma Run.pi {I : Type} [Fintype I] {Ω α : I → Type}
    [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {x : ∀ i, Reel C (Ω i) (α i)}
    (hx : ∀ i, (x i).Run) : (pi x).Run :=
  ⟨Roll.pi (fun i => (hx i).toRoll),
    (eventually_all.mpr (fun i => (hx i).anchors)).mono fun _ => Anchor.pi⟩

end Reel

namespace Lab

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable (L : Lab C v P) {x : Reel C Ω α} {y : Reel C Ω' β}

def pay (x : Reel C Ω α) (t : Test P α) :=
  limUnder atBot (fun h => L.mount x h t) - x.price v 0

lemma pay_eq (hx : x.Run) {h} (a : x.Anchor h) (t : Test P α) :
    L.pay x t = L.mount x h t - x.price v 0 := by
  have k : Tendsto (fun d => L.mount x d t) atBot (𝓝 (L.mount x h t)) :=
    tendsto_const_nhds.congr'
      (hx.anchors.mono fun _ b => L.mount_anchor hx.toRoll a b t)
  rw [pay,k.limUnder_eq]

lemma pay_plain (hx : x.Run) {t : Test P α} (ht : tape t = 0) :
    L.pay x t = x.up v (manifest S K t) := by
  obtain ⟨h,a⟩ := hx.anchors.exists
  rw [L.pay_eq hx a,L.mount_plain hx.toRoll h ht,a.free hx.toRoll v (good_manifest _ _ _)]
  rfl

lemma pay_exact (hx : x.Run) (d : ℝ) (f : α → β) :
    L.pay x (.exact d f) = x.up v (send d f) := by
  rw [L.pay_plain hx (tape_exact ..),manifest_exact]

lemma pay_zero (hx : x.Run) : L.pay x 0 = 0 := by
  rw [L.pay_plain hx (map_zero _),map_zero,Reel.up_zero]

private lemma low (t : Test P α) :
    ∀ᶠ h : ℝ in atBot, ∀ r ∈ t, h ≤ r.depth := by
  induction t using Test.induction with
  | zero => simp
  | step r t ih =>
    filter_upwards [eventually_le_atBot r.depth,ih] with h a b
    intro z hz
    rcases Test.mem_add.mp hz with g|g
    · rwa [Test.mem_singleton.mp g]
    · exact b z g

lemma pay_mono (hx : x.Run) {t u : Test P α} (g : t ≤ u) :
    L.pay x t ≤ L.pay x u := by
  obtain ⟨h,a,b⟩ := (hx.anchors.and (low t)).exists
  rw [L.pay_eq hx a,L.pay_eq hx a]
  exact sub_le_sub (L.mount_mono hx.toRoll g b) le_rfl

lemma pay_iso {e E} (i : x.Iso y e E) (hy : y.Run) (t : Test P β) :
    L.pay x (t.pull e) = L.pay y t := by
  obtain ⟨h,b⟩ := hy.anchors.exists
  rw [L.pay_eq (i.run hy) (i.anchor b),L.pay_eq hy b,L.mount_iso i hy.toRoll]
  have h := i.price hy.toRoll v good_zero
  rw [map_zero] at h
  rw [h]

lemma pay_iso_same {y : Reel C Ω' α} {E} (i : x.Iso y (.refl _) E)
    (hy : y.Run) (t : Test P α) : L.pay x t = L.pay y t := by
  simpa using L.pay_iso i hy t

lemma pay_prod (hx : x.Run) (hy : y.Run) (t : Test P α) (u : Test P β) :
    L.pay (x.prod y) (t.pull Prod.fst + u.pull Prod.snd) = L.pay x t + L.pay y u := by
  obtain ⟨h,a,b⟩ := (hx.anchors.and hy.anchors).exists
  rw [L.pay_eq (hx.prod hy) (a.prod b), L.pay_eq hx a, L.pay_eq hy b,
    L.mount_prod hx.toRoll hy.toRoll, hx.toRoll.base_prod hy.toRoll, add_sub_add_comm]

lemma pay_convex {y z : Reel C Ω α} (hx : x.Run) (hy : y.Run) (hz : z.Run)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (w : Reel.Blend s x y z)
    (p : x.price v 0 = z.price v 0) (q : y.price v 0 = z.price v 0)
    (t u : Test P α) (a b : ℝ) :
    L.pay z (t + u.shift ((1-s)*a+s*b)) ≤
      (1-s)*L.pay x (t + u.shift a) + s*L.pay y (t + u.shift b) := by
  obtain ⟨h,i,j,k⟩ := (hx.anchors.and (hy.anchors.and hz.anchors)).exists
  rw [L.pay_eq hx i, L.pay_eq hy j, L.pay_eq hz k,p,q,mul_sub,mul_sub,
    ← add_sub_add_comm, ← add_mul, sub_add_cancel, one_mul]
  exact sub_le_sub (L.mount_convex hx.toRoll hy.toRoll hz.toRoll hs w h t u a b) le_rfl

lemma pay_move {y : Reel C Ω α} (hx : x.Run) (hy : y.Run)
    (p : x.price v 0 = y.price v 0)
    {t : Test P α} (ht : tape t = 0)
    (M : ℝ → Reel C Ω α)
    (zero : M 0 = y)
    (hr : ∀ a, (M a).Roll)
    (reach : ∀ a, (M 0).Reaches (M a))
    (step : ∀ a b (s : ℝ), s ∈ Set.Ioo 0 1 →
      Reel.Blend s (M a) (M b) (M ((1-s)*a+s*b)))
    {d : ℝ} (c : Reel.Chase x (M 1) (manifest S K t) d)
    (u : Test P α) :
    L.pay x (u+t) = L.pay y u + d := by
  obtain ⟨h,a,b⟩ := (hx.anchors.and hy.anchors).exists
  rw [L.pay_eq hx a, L.pay_eq hy b, p, add_comm u,
    L.mount_chase hx.toRoll (hr 1) c ht, L.mount_flat M hr reach step, zero,
    add_sub_right_comm]

end Lab

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
