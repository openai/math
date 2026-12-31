module

public import OAI.NumberTheory.Langlands.CuffHeart
public import OAI.NumberTheory.Langlands.Price.HeartScan

/-!
# Cuffs and image reading
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace Price

open CategoryTheory TriCat
open scoped Ac

variable {C : TriCat.{0}} {X Y Z V W : C}
  (P : Price C)
  {G : Type*} [AddCommGroup G] {v : C → G}
  {b : ℝ}

lemma readIm_cuffed_pre (h : IsCharge v)
    (hx : P.Ioc b (b + 1) X)
    (hz : P.Ioc b (b + 1) Z)
    {q : X ⟶ Y} (k : Cuffed q) (f : Y ⟶ Z) :
    P.readIm v b (q ≫ f) = P.readIm v b f := by
  obtain ⟨p,d,k⟩ := k
  have hy := k.chain.ioc hx
  have m := (Cuts.cuffPair_iff (P := P.toCuts)
    (X := ⟨_,hx⟩) (Y := ⟨_,hy⟩) (p := .heart p)
    (q := .heart q) (d := .heart d)).mp k
  exact P.readIm_epi h m.epic (Z := ⟨_,hz⟩) (.heart f)

/-- Square up to a cuff, sources and targets in the heart. -/
lemma readIm_cuffed (h : IsCharge v)
    (hx : P.Ioc b (b + 1) X)
    (hz : P.Ioc b (b + 1) Z)
    {q : X ⟶ Y} (k : Cuffed q) {f : Y ⟶ Z}
    {g : V ⟶ W} (a : X ≅ V) (c : Z ≅ W)
    (sq : q ≫ f ≫ c.hom = a.hom ≫ g) :
    P.readIm v b f = P.readIm v b g := by
  rw [← P.readIm_cuffed_pre h hx hz k f]
  exact P.readIm_iso h b a c (by rwa [Category.assoc])

lemma readIm_cuff_post (h : IsCharge v)
    (hx : P.Ioc b (b + 1) X)
    (hz : P.Ioc b (b + 1) Z)
    {p d : X ⟶ X} {q : X ⟶ Y} (k : CuffPair p q d) (f : Z ⟶ X) :
    P.readIm v b (f ≫ d) = P.readIm v b (f ≫ q) := by
  have hy := k.chain.ioc hx
  have m := (Cuts.cuffPair_iff (P := P.toCuts)
    (X := ⟨_,hx⟩) (Y := ⟨_,hy⟩) (p := .heart p)
    (q := .heart q) (d := .heart d)).mp k
  obtain ⟨r,B,a,c,ha,hc,hp,e⟩ := m.ses
  have hd : q ≫ r.unheart = d := congrArg Mor.unheart e
  rw [← hd, ← Category.assoc]
  exact P.readIm_mono h (X := ⟨_,hz⟩) (.heart (f ≫ q)) (m.kernel e).1

end Price
end OAI.NumberTheory.Langlands
