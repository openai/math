module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Choir
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Throb
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.InletSpill
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Inlet.Reset
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Credit
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Clean

/-!
# From halos to chorus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Compatible R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}
variable {s : Spin} {H : Axes R}

private def Under {Y : Reg R} (y : BS Y) (t : ℝ) (x : Y.Cut) :=
  x ≤ y.s.ge t ∧ Credit Y.b (-3) x

private lemma under_sup {Y : Reg R} {y : BS Y} {t : ℝ} {J : Sort*} {x : J → Y.Cut}
    (h : ∀ j, Under y t (x j)) : Under y t (⨆ j, x j) :=
  ⟨iSup_le (fun j => (h j).1),Credit.iSup _ (fun j => (h j).2)⟩

private lemma bill {Y : Reg R} {y : BS Y} {t : ℝ} {x : Y.Cut}
    (a : ℝ) (h : Under y t x) :
    CoverBill Y.b (a + (y.sur t - a)) x := by
  rw [add_sub_cancel]
  exact ⟨nrk_mono h.1,h.2⟩

private lemma allow {Y : Reg R} (y : BS Y) (F : BS W) (hf : F.mean = 0)
    {a : ℝ} (hy : y.mean ≤ a) (h : ∀ t, F.sur t ≤ y.sur t) {P : ℝ → ℝ → Prop}
    (k : ∀ t, -1 ≤ t → P t (y.sur t - F.sur t)) :
    Allowance a P :=
  ⟨_,fun t => sub_nonneg.mpr (h t),integrable_sur_diff ..,
    by rwa [integral_sur_diff,hf,sub_zero],k⟩

namespace Dial
variable {m : ℕ} {u : Inlet H s.k} {i : Ink T}
variable {d : Dial T (Grid s) U W} {f : u.I → BS W}
variable {pz : Leaf T (Twin m) Z} {p : Leaf T A X} {k : A → Fin s.d → ℤ}
variable {l : Lens} {sh lg : Shoal} (tune : Tuning s l sh lg)
variable (c : d.Choir u f pz p k sh lg i)
include tune c

private lemma brief :
    Allowance 0.0001 fun t a =>
      CoverBill ((H l.f).E.tensor (Z ⊗ᵣ W).b) ((u.mixer.put f).sur t + a)
        ((d.sensor ((u.mixer.put f).s.ge t) pz).pool H l) := by
  have warm := tune.shortRoom.warm
  obtain ⟨y,hy,k⟩ := u.spill tune.shortRoom id _ c.brief
  simp_rw [id_eq,u.valid.slide] at k
  refine allow y _ (u.valid.mean_zero fun j => (c.signal j).mean) hy ?_ ?_
  · intro t
    refine mosaic (A := u.dock warm) (u.reset_grid warm Function.injective_id)
      (y.s.ge t) _ (fun z => ⟨_,(d.slide_sur _ pz (skewTo z) _).ge,?_⟩)
    exact (k z _ (by positivity) tune.shortDepth t).1
  · intro t ht
    refine bill (y := y) (t := t) _ ?_
    refine under_sup (fun z => ?_)
    have := k z _ (by have := l.pos; positivity) le_rfl t
    rw [slide_ge] at this
    exact ⟨this.1,this.2 ht⟩

private lemma swell :
    Allowance (10/s.u^9) fun t a =>
      ∀ e, e ≤ 3/s.u^10 →
        CoverBill ((s.surf (H s.A)).tensor (X ⊗ᵣ W).b) ((u.mixer.put f).sur t + a)
          (d.wind ((u.mixer.put f).s.ge t) p k H e) := by
  have warm := tune.longRoom.warm
  obtain ⟨y,hy,h⟩ := u.spillMany tune.longRoom id _ c.swell
  simp_rw [id_eq,u.valid.slide] at h
  refine allow y _ (u.valid.mean_zero fun j => (c.signal j).mean) hy ?_ ?_
  · intro t
    have cv := columns_cover (d := s.d) (fun _ => u.reset_grid warm Function.injective_id)
    refine mosaic (A := u.field warm s.d) cv (y.s.ge t) _ (fun z =>
      ⟨_,(d.slide_sur _ p (fun x => key (k x) z) _).ge,?_⟩)
    exact (h z (fun _ => s.A/2^s.k) (fun _ => by positivity)
      (by simpa using tune.longDepth) t).1
  · intro t ht e he
    refine bill (y := y) (t := t) _ ?_
    refine under_sup fun z => under_sup fun w => under_sup fun hw => under_sup fun hk => ?_
    have := h z w hw (hk.le.trans he) t
    rw [slide_ge] at this
    exact ⟨this.1,this.2 ht⟩

lemma Choir.chorus [i.Good] : d.Chorus (u.mixer.put f) pz p k H i l where
  cap := u.valid.range (fun j => (c.signal j).cap)
  credit t ht := (u.valid.credit f (fun j => (c.signal j).cap) t).lower (by linarith)
  air := u.valid.air d c.stopped
  pulse := c.pulse
  low t ht g := by
    change Credit _ _ (d.swipe _ pz (skewTo g))
    rw [← slide_ge, ← u.valid.slide]
    exact (u.valid.credit _ (fun j => (c.brief j).cap g) t).lower (by linarith)
  short := Dial.brief tune c
  long := Dial.swell tune c

end Dial
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
