/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Salvo
public import OAI.NumberTheory.RankCircuits.Rectangle.Sale
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Post

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open Flow HX DeskTheory

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

variable {S : Scene} {g : Setup k₀.K S} {W : Type}

open Spectrum Sharp in
lemma Chip.tag_div {A : Atlas k₀ p n b} (c : A.Chip) {s : Stamp} (l : s.b ≤ b)
    {α : Type} {d : Desk g α} {σ : Gal(k₀.K/ℚ)} {f : α → 𝓞 k₀.K}
    (h : PowerTag σ.toAlgHom.toRingHom s.toBand (s.m n) d f) (E : Frame S) :
    c.P.overMap _ ((c.room s).beta σ) ∣ wave (d.world ⟨p,c.v⟩) E c.cell f := by
  unfold Cabin.beta B
  by_cases t : c.Lit s
  · rw [room_on t,wave_tag]
    exact h ⟨p,c.v⟩ E _ (at_slot t l)
  · simp [room_off t]

open Module
variable {L : Type} [Fintype L]
local notation "I" => Gal(k₀.K/ℚ) × L

def lanesSale (k₀ : StationField) (L : Type) : ℝ :=
  (finrank ℚ k₀.K : ℝ)^2 * Nat.card L

/-- Error allowance per embedding. -/
def lint (_ : Atlas k₀ p n b) (L) (m : ℕ) :=
  lanesSale k₀ L * m * (ell p * (2*b*n) + 1) * Real.exp (-n)

omit [Fintype L] in
lemma card_sale : (Nat.card (I × Arch k₀.K) : ℝ) = lanesSale k₀ L := by
  rw [Nat.card_prod,Nat.card_prod,IsGalois.card_aut_eq_finrank]

  have e : Nat.card (Arch k₀.K) = finrank ℚ k₀.K := by
    simp [Arch,Nat.card_eq_fintype_card,Embeddings.card]
  rw [e,lanesSale]
  push_cast; ring

omit [Fintype L] in
lemma lint_covers (hb : 0 ≤ b) (m : ℕ) (v) :
    lanesSale k₀ L * m * (ell p * (2*b*n*(1+A.g.err)) + (A.P v).μ) ≤
      2*b*n * (m * ell p * lanesSale k₀ L) + A.lint L m := by
  have e := ell_pos p
  have pos : 0 ≤ lanesSale k₀ L := by unfold lanesSale; positivity
  calc
    _ ≤ lanesSale k₀ L * m * (ell p * (2*b*n*(1+Real.exp (-n))) + Real.exp (-n)) := by
      gcongr
      · exact A.fine
      · exact A.tiny v
    _ = _ := by rw [lint]; ring

def wrap (z : Gal(k₀.K/ℚ) → L → 𝓞 k₀.K) := fun i : I => z i.1 i.2

omit [Fintype L] in
lemma test_read {t : Kit k₀.K} {α : Type} (z : α → Gal(k₀.K/ℚ) → L → 𝓞 k₀.K) {h m}
    {P : Ports} :
    Test.exact (P := P) h (Sale.read t p m ∘ z) ≤
      Test.exact h (digit p m ∘ (stave t.b ∘ (wrap ∘ z))) := by
  refine Test.exact_le.mpr (fun a a' ag => ?_)
  ext σ i
  have := congrFun (ag.eq le_rfl) ((σ,i.1),i.2)
  simpa [Sale.read,Kit.coord,stave,digit,wrap] using this

abbrev dusk : A.Chip → ℕ := fun c => A.g.depth c.P (2*b*n) c.i

omit [Fintype L] in
lemma dusk_long (hb : 0 ≤ b) (c : A.Chip) : c.beat ≤ A.dusk c :=
  ceilDepth_le.mpr ((mul_le_mul_of_nonneg_left (by gcongr; linarith)
    c.cell.pos'.le).trans (A.g.depth_fit c.P (2*b*n) c.i))

variable {s : Stamp}
local notation "lat" => A.berth («I» := L) s ⟨0,0⟩
local notation "sep" => A.berth («I» := L) s ⟨1,0⟩

variable {M : Gal(k₀.K/ℚ) → Matrix L L k₀.K} {r : A.Rod L L}
  {X : A.Land L} {m : ℕ} [DeskTheory.Laws g]

lemma discount (hb : 0 ≤ b) (l : s.b ≤ b) (t : Kit k₀.K)
    (int : ∀ σ, Integral (M σ))
    (note : A.Note s r (fun _ => M))
    (base : lat ≤ X) (maps : lat ≤ r.pull X)
    (pk : sep ≤ (ballast (m:ℤ)).pen.pull X)
    (ud : sep ≤ (gust A.dusk).pen.pull X)
    {saving : ℝ} (le : saving ≤ (∑ v, wt k₀.K * A.fee X sep v) - A.lint L m) :
    Sale.Discount g t s.toBand (s.m n) p M (2*b*n) m saving := by
  refine ⟨fun v => A.fee X sep v - A.lint L m, le.trans ?_,?_⟩
  · simp only [mul_sub,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,wt_total,one_mul]
  intro v α d z mask q
  obtain ⟨x,y,tag⟩ := mask
  have cp : A.g.Coupon (A.P v) (d.world ⟨p,v⟩) m (2*b*n) (wrap ∘ z) (A.fee X sep v) := by
    let E : Spectrum.Frame S := Classical.ofNonempty
    refine ⟨E, fun i => len X sep ⟨v,i⟩, fun i => ?_,le_rfl⟩
    let c : A.Chip := ⟨v,i⟩
    have el : lat c = lanes L (c.room s).lat := by simp only [lane_reduce]; rfl
    have es : sep c = lanes L (c.room s).sep := by simp only [lane_reduce]; rfl
    change Value _ _ _ _ _ (c.P.len (X c) (sep c))
    rw [es]
    let : Finite α := (show ∀ C : Ctx g.flow, Finite C.Ω from fun C => inferInstance) d.ctx
    refine (note c).value int ⟨m,A.dusk c⟩ (el.ge.trans (base c)) (el.ge.trans (maps c))
      ?_ (fun _ m => ud c (es.ge m)) _ _ _ _ x y
      (fun σ j => c.tag_div l (tag σ j) E)
    introv hy
    change (↑(c.P.pp ^ m) : c.P.F) • _ ∈ _
    rw [← zpow_natCast]; exact pk c (es.ge hy)
  have h := ((A.g.price t.b d (by positivity) cp).smaller (test_read z)) q
  rw [zero_add,card_sale] at h
  rw [← Nat.card_eq_fintype_card]
  change _ ≤ _ + (2*b*n * (m*ell p*lanesSale k₀ L) - (A.fee X sep v - A.lint L m))
  exact h.trans (add_le_add le_rfl (by linarith [A.lint_covers (L:=L) hb m v]))
end Atlas
end OAI.NumberTheory.RankCircuits.Square
