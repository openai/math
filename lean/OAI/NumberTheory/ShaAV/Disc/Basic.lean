module

public import OAI.NumberTheory.ShaAV.Disc.Defs

/-!
# Elementary consequences of the disc properties
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV.AV.Params

variable {X : AV} {p : X.Params} {w : World} {s t : Fin X.g → ℂ}

@[simp] theorem disc_zero [DiscKit] (p : X.Params) (w : World) :
    p.disc w 0 = 0 := by
  obtain ⟨_, h⟩ := DiscKit.local_disc p w
  exact h.zero

namespace Disc

section

variable {r : ℝ} (h : p.Disc w r)
include h

lemma zero_lt : w.sup (0 : Fin X.g → ℂ) < r := by simpa using h.pos

lemma ne (ht : w.sup t < r) : X.coord (p.disc w t) X.den ≠ 0 :=
  (h.reg ht).1

lemma inj (hs : w.sup s < r) (ht : w.sup t < r)
    (hst : p.disc w s = p.disc w t) : s = t := by
  rw [← h.eval hs, ← h.eval ht, hst]

lemma lip_zero (ht : w.sup t < r) :
    X.chord w (p.disc w t) 0 ≤ w.sup t / r := by
  simpa only [h.zero, sub_zero] using h.lip ht h.zero_lt

lemma antilip_zero (ht : w.sup t < r) :
    w.sup t ≤ X.chord w (p.disc w t) 0 / r := by
  simpa only [h.zero, sub_zero] using h.antilip ht h.zero_lt

lemma eval_lt {x} (hx : X.chord w x 0 < r ^ 2) : w.sup (p.eval x) < r := by
  obtain ⟨t, ht, rfl⟩ := h.surj hx
  rwa [h.eval ht]

lemma disc_eval {x} (hx : X.chord w x 0 < r ^ 2) : p.disc w (p.eval x) = x := by
  obtain ⟨t, ht, rfl⟩ := h.surj hx
  rw [h.eval ht]

lemma reg_of_lt {x} (hx : X.chord w x 0 < r ^ 2) : p.Reg x := by
  obtain ⟨t, ht, rfl⟩ := h.surj hx
  exact h.reg ht

variable [X.Standard] [X.Algebraic]

lemma add_lip_zero (x : X) (ht : w.sup t < r) :
    X.chord w (x + p.disc w t) x ≤ w.sup t / r := by
  simpa only [h.zero, sub_zero, add_zero] using h.add_lip x ht h.zero_lt

lemma add_antilip_zero (x : X) (ht : w.sup t < r) :
    w.sup t ≤ X.chord w (x + p.disc w t) x / r := by
  simpa only [h.zero, sub_zero, add_zero] using h.add_antilip x ht h.zero_lt

end

section Unit

variable (h : p.Disc w 1)
include h

lemma chord_eq (hs : w.sup s < 1) (ht : w.sup t < 1) :
    X.chord w (p.disc w s) (p.disc w t) = w.sup (s - t) :=
  le_antisymm (by simpa using h.lip hs ht) (by simpa using h.antilip hs ht)

lemma chord_zero (ht : w.sup t < 1) :
    X.chord w (p.disc w t) 0 = w.sup t := by
  simpa only [h.zero, sub_zero] using h.chord_eq ht h.zero_lt

variable [X.Standard] [X.Algebraic]

lemma add_chord_eq (x : X) (hs : w.sup s < 1) (ht : w.sup t < 1) :
    X.chord w (x + p.disc w s) (x + p.disc w t) = w.sup (s - t) :=
  le_antisymm (by simpa using h.add_lip x hs ht) (by simpa using h.add_antilip x hs ht)

lemma add_chord_zero (x : X) (ht : w.sup t < 1) :
    X.chord w (x + p.disc w t) x = w.sup t := by
  simpa only [h.zero, sub_zero, add_zero] using h.add_chord_eq x ht h.zero_lt

end Unit

lemma shrink {r' r : ℝ} (h : p.Disc w r) (h' : 0 < r') (le : r' ≤ r) :
    p.Disc w r' := by
  have hinv := one_div_le_one_div_of_le h' le
  simp only [one_div] at hinv
  have hgauss : ∀ {F : MvPowerSeries (Fin X.g) ℂ} {a b : ℝ}, a ≤ b →
      w.Gauss (fun _ => r) F a → w.Gauss (fun _ => r') F b :=
    fun hab hF =>
      ⟨fun x hx => hF.converges x (fun i => lt_of_lt_of_le (hx i) le),
       fun x hx => (hF.bound x (fun i => lt_of_lt_of_le (hx i) le)).trans hab⟩
  have hana : ∀ {f : (Fin X.g → ℂ) → ℂ}, w.Analytic (fun _ => r) f →
      w.Analytic (fun _ => r') f :=
    fun hf u hu => hf u (fun i => lt_of_lt_of_le (hu i) le)
  have weaker {u : Fin X.g → ℂ} {d : ℝ} (hd : d ≤ w.sup u / r) : d ≤ w.sup u / r' := by
    mist only [h', le, hd]
  have weaker' {u : Fin X.g → ℂ} {d : ℝ} (hd : w.sup u ≤ d / r) : w.sup u ≤ d / r' := by
    mist only [h', le, hd]
  refine {
    pos := h'
    le := le.trans h.le
    mat a j := (h.mat a j).trans hinv
    zero := h.zero
    reg ht := h.reg (ht.trans_le le)
    eval ht := h.eval (ht.trans_le le)
    lip hs ht := weaker (h.lip (hs.trans_le le) (ht.trans_le le))
    antilip hs ht := weaker' (h.antilip (hs.trans_le le) (ht.trans_le le))
    surj := ?_
    analytic j := hana (h.analytic j)
    aff_bound ht j := (h.aff_bound (ht.trans_le le) j).trans hinv
    seriesAt ht j := h.seriesAt (ht.trans_le le) j
    gauss j := hgauss hinv (h.gauss j)
    act hg hp hw _ ht := h.act hg hp hw (ht.trans_le le)
    add_lip x _ _ hs ht := weaker (h.add_lip x (hs.trans_le le) (ht.trans_le le))
    add_antilip x _ _ hs ht := weaker' (h.add_antilip x (hs.trans_le le) (ht.trans_le le))
    add_surj := ?_
    add_ne hi _ ht := h.add_ne hi (ht.trans_le le)
    add_peak hi _ ht := h.add_peak hi (ht.trans_le le)
    add_analytic hi j := hana (h.add_analytic hi j)
    add_seriesAt_eval hi _ ht j := h.add_seriesAt_eval hi (ht.trans_le le) j
    add_gauss_eval hi j := hgauss le_rfl (h.add_gauss_eval hi j)
    add_form_analytic hi _ _ hf := hana (h.add_form_analytic hi hf)
    add_form_seriesAt_eval hi _ _ hf _ ht := h.add_form_seriesAt_eval hi hf (ht.trans_le le)
  }
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := h.surj (x := x) (by mist only [h', le, hx])
    exact ⟨t, by mist only [h', le, hx, h.antilip_zero ht], rfl⟩
  · intro _ _ x y hy
    obtain ⟨t, ht, rfl⟩ := h.add_surj (x := x) (y := y) (by mist only [h', le, hy])
    exact ⟨t, by mist only [h', le, hy, h.add_antilip_zero x ht], rfl⟩

end Disc
end SAV.AV.Params
