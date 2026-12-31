module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.LitCity.Valid.Terminate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Load
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MarketAPI

/-!
# A lit market
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.LitCity
private lemma scale_aux {G : Type*} [AddCommGroup G] [Module ℚ G] (q : ℚ) (x : G) :
    q • x = x + (q - 1) • x := by rw [sub_smul,one_smul]; abel

open AG Mint Filter Ordnance Setting Lab
variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ α I : Type} [Finite σ] [Preorder I]
    {T : Node.Tower R.k I} {C : City S σ T} [C.Flourishes]
    {L : LitCity A α C} {b : A.ChartBook σ} {a : I} {i : C.cells a}

namespace Valid

variable [R.Valid] [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    (v : L.Valid b) (port : A.D.Portrait)
    {j : ℕ} {ξ η ζ : (T.obj a).E}
include v port

lemma tunes (s : Interval)
    (h : ∀ (i : C.cells a) (x y : C.Script i),
      C.Voucher i x j ξ → C.Voucher i y j η →
        ∃ d, ∃ k : C.cells d, ∃ m : C.Move i k, s.hears _ (m.script x) (m.script y)) :
    (L.post a).Tunes b j ξ η s := by
  intro y oy i r t
  obtain ⟨d,k,m,h⟩ := h i r.script t.script r.voucher t.voucher
  obtain ⟨z,hz,l,f,hl,e⟩ := v.terminate port oy m
  have g := Interval.hears_lift f h
  erw [← e,← e] at g
  exact ⟨z,hz,l,l,hl,hl,g⟩

variable (market : C.Market)
include market

lemma equal (eq : EO.part j ξ = EO.part j η) :
    (L.post a).Tunes b j ξ η .equal :=
  v.tunes port _ fun _ _ _ hx hy => market.agree hx hy eq

lemma scale (q : ℚ) (eq : EO.part j ξ = q • EO.part j η) :
    (L.post a).Tunes b j ξ η (.scale q) :=
  v.tunes port _ fun _ _ _ hx hy =>
    market.mix (q-1) hx hy hy (eq.trans (scale_aux q (EO.part j η)))

lemma mixes (q : ℚ) (eq : EO.part j ξ = EO.part j η + q • EO.part j ζ) :
    (L.post a).Mixes b j ξ η ζ q := by
  intro y oy i r s t
  obtain ⟨d,k,m,h⟩ := market.mix (i := i) q r.voucher s.voucher t.voucher eq
  obtain ⟨z,hz,l,f,hl,e⟩ := v.terminate port oy m
  have g := f.blend h
  erw [← e,← e,← e] at g
  exact ⟨z,hz,l,l,l,hl,hl,hl,g⟩

end Valid
end WT.LitCity
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
