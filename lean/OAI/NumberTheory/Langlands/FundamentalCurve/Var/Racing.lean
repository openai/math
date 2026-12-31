module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Spot

/-!
# Snapshots to sliding certificate
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Slide Filter Topology

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
  {K : Kite M ι L} {n : ℕ}
variable {G F : FlagChain L n} {C : ∀ i, G.Cell i} {J : ∀ i, F.Cell i}
variable {p q : Price n} {i : Fin n} {A B R η δ ε l : ℝ}
variable {x : M.Probe ι} {Y : M.Sq ι}

lemma box_more (h : Box (R-1) p) : Box R p := ⟨h.1,h.2.trans (by linarith)⟩

namespace Kite

namespace Spot
variable (w : Spot K G C F J Y R η)
include w

lemma track (hp : Box R p) (x) : |K.W F x p - K.W G x p| ≤ η := by
  rw [abs_sub_le_iff]
  unfold W
  constructor
  · rw [sub_le_iff_le_add]
    exact F.pressure_le_real _ _ (fun u hu => by
      linarith only [G.le_pressure_real (K.h x) p hu,(abs_le.mp (w.pay p hp u)).2])
  · rw [sub_le_iff_le_add]
    exact G.pressure_le_real _ _ (fun u hu => by
      linarith only [F.le_pressure_real (K.h x) p hu,(abs_le.mp (w.pay p hp u)).1])

lemma perk_cap {b : ℝ} (hp : Box R p) (hl : 0 ≤ l)
    (c : K.Cap F x p l (J i) b) : K.Cap G x p l (C i) (b + (2+l)*η) := by
  intro u hu
  linarith only [(abs_le.mp (w.track hp x)).2, (abs_le.mp (w.pay _ hp u)).1,c u hu,
    mul_le_mul_of_nonneg_left (w.perk u i) hl]
end Spot

private def err (R B : ℝ) := 2*R*(1+B+R) + B*(2+2*R) + 2*R + 1

private lemma err_nn (pR : 0 ≤ R) (pB : 0 ≤ B) : 0 ≤ err R B := by unfold err; positivity

variable [CutOK L]
variable {U : ℝ → M.Probe ι → Price n → ℝ}

variable (s : K.Laws) (hg : K.regular G) (hy : M.PD Y) (pB : 0 ≤ B)
include s hg hy pB

private lemma Photo.price {v r} {t : F.Cell i}
    (w : Spot K G C F J Y R η) (pη : 0 ≤ η) (sm : δ ≤ η)
    (h : Click (R-1) p q i l) (hr : |r| ≤ R)
    (c : K.Photo F Y (K.rate G Y i.castSucc) δ U x v p q l (J i) t) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      (U h (x + h • v) (shift q (h * rent Y v)) -
        U h (x + h • v) (shift p (h * rent Y v)) -
        (K.W F x q - K.W F x p)) / h ≤
      r * (K.W G x q - K.W G x p) + l * K.call G Y B C i r -
        K.penalty G B C x p q i l + err R B * η := by
  obtain ⟨u,hu,du,rk',mk⟩ := w.claim i t c.ok
  have a := s.call_witness hg hy pB C r u hu
  change K.d Y u.val - K.rate G Y i.castSucc + _ - _ ≤ _ at a
  have pR := (abs_nonneg r).trans hr
  have b : (K.d Y t.val - K.rate G Y i.castSucc) + B * rk (t ⊓ J i) - r * rk t ≤
      K.call G Y B C i r + (1+B+R) * η := by
    have : |r * (rk u - rk t)| ≤ R*η := by rw [abs_mul]; gcongr
    linarith only [a,du,mul_le_mul_of_nonneg_left mk pB,(abs_le.mp this).2]
  have cap := (w.perk_cap (box_more h.before) h.pos.le c.unlock).penalty s hg h pB

  have d : |r * (l*rk t - (K.W G x q - K.W G x p))| ≤ R*(η+η) := by
    rw [abs_mul, ← c.rank, sub_sub_sub_comm]
    exact mul_le_mul hr ((abs_sub ..).trans (add_le_add
      (w.track (box_more h.after) x) (w.track (box_more h.before) x))) (abs_nonneg _) pR
  have lr : l ≤ 2*R := by linarith [h.len]
  have e : l*(1+B+R)*η + B*(2+l)*η ≤ 2*R*(1+B+R)*η+B*(2+2*R)*η := by gcongr
  filter_upwards [c.speed] with h' ch
  apply ch.trans
  unfold err
  linarith only [sm,mul_le_mul_of_nonneg_left b h.pos.le, cap, (abs_le.mp d).2,e]

omit pB

lemma Road.success (road : K.Road G C Y A) : K.SessionOK G C Y A := by
  intro B pB R PR ε pε
  have pR : 0 ≤ R := by linarith
  let η := ε / (2 + R * err R B)
  have he := err_nn pR pB
  have pη : 0 < η := by unfold η; positivity
  have goal : η*(2 + R*err R B) = ε := div_mul_cancel₀ _ (by positivity)
  have small : η*2 ≤ ε := by rw [← goal]; gcongr; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨δ,pδ,sm,w⟩ := spots (C := C) s hg hy pη R
  obtain ⟨F,J,U,c,k⟩ := road R PR δ pδ
  specialize w c
  refine ⟨U,k.lip, ?_, ?_⟩
  · filter_upwards [k.steady] with h st x p hx hp
    exact (abs_sub_le ..).trans ((add_le_add (st x p hx hp) (w.track hp x)).trans (by linarith))

  intro ι' _ z t p q j l path x v r hx hi lo _ hr hf _
  let fee a := r a * (K.W G x (q a) - K.W G x (p a)) + l a * K.call G Y B C (j a) (r a) -
    K.penalty G B C x (p a) (q a) (j a) (l a)
  let step h a p := U h (x + h • v a) (shift p (h * rent Y (v a)))
  let d h p := (U h x p - K.W F x p)/h
  have ride (a) : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (step h a (q a) - step h a (p a) - (U h x (q a) - U h x (p a))) / h +
      (d h (q a) - d h (p a)) ≤ fee a + err R B * η := by
    have m : Click (R-1) (p a) (q a) (j a) (l a) :=
      ⟨path.pos _,path.before _,path.after _,path.step _⟩
    obtain ⟨_,snap⟩ := k.capture hx m (v a)
    filter_upwards [snap.price s hg hy pB w pη.le sm m (hr a)] with h ch
    refine le_trans ?_ ch
    unfold d step
    exact le_of_eq (by ring)
  have hi' := k.high (by linarith) (box_more path.start) hi
  have lo' := k.low (by linarith) (box_more path.finish) lo
  filter_upwards [hi',lo', eventually_all.mpr ride] with h H L W
  have b := Finset.sum_le_sum (s := Finset.univ) (fun a _ => W a)
  rw [Finset.sum_add_distrib, path.telescope, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, show d h z = 0 by simp [d,H], sub_zero] at b

  change _ ≤ d h t at L
  have e := mul_le_mul_of_nonneg_right hf (mul_nonneg he pη.le)
  unfold step at b
  -- align goal
  change K.e (M.square x) Y - sales (K.rate G Y) t + _ ≤ ε + ∑ a, fee a
  linarith only [pη,goal,sm,L,b,e]

end Kite
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
