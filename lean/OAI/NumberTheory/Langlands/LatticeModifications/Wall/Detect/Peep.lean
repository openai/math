module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Detect
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flicker
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


namespace Detect
open Space Shape MulOpposite Topology

variable {A B : R.Alg} {l : ℕ} {Z : Space R.k} {f : Z ⟶ S.atlas l}
  {P : (S.gd l).Action f} {U : Subgroup R.JAll}
  (e : Detect P U)

/-- The branch at z is detected after shifting an inspector by j. -/
def Seen [PerfectRing A R.p] (x : Inspector S A) (z : Z A) (j : R.JAll) : Prop :=
  ∃ b : Badge S A, b.inspector = j • x ∧ e.rel b z

def Chance (x : Inspector S A) (z : Z A) (p : PrimeSpectrum A) (j : R.JAll) : Prop :=
  ∃ (T : Prism R.k) (φ : A ⟶ T.R), primeMap φ T.star = p ∧ e.Seen (x.map φ) (Z.map φ z) j

variable {e} {x : Inspector S A} {z z' : Z A} {p : PrimeSpectrum A} {j k : R.JAll}

lemma Seen.map [PerfectRing A R.p] [PerfectRing B R.p] (h : e.Seen x z j) (φ : A ⟶ B) :
    e.Seen (x.map φ) (Z.map φ z) j := by
  obtain ⟨b,h,hz⟩ := h
  exact ⟨b.map φ, by rw [← b.map_inspector,h,Inspector.map_smul], e.map φ b z hz⟩

lemma Seen.chance [PerfectRing A R.p] (h : e.Seen x z j) (p : PrimeSpectrum A) :
    e.Chance x z p j := by
  obtain ⟨T,φ,hp⟩ := Prism.of_prime p
  exact ⟨_,φ,hp,h.map φ⟩

lemma Chance.pull {φ : A ⟶ B} {q}
    (h : e.Chance (x.map φ) (Z.map φ z) q j) : e.Chance x z (primeMap φ q) j := by
  obtain ⟨T,ψ,rfl,h⟩ := h
  exact ⟨T,φ ≫ ψ,primeMap_comp ..,by rwa [x.map_comp,Z.map_comp]⟩

lemma Chance.smul (h : e.Chance x z p j) (k) :
    e.Chance (k • x) z p (j*k⁻¹) := by
  obtain ⟨T,φ,hp,b,hb,hz⟩ := h
  exact ⟨T,φ,hp,b,by rw [hb,x.map_smul, ← mul_smul,inv_mul_cancel_right],hz⟩

lemma Chance.pair (h : e.Chance x z p j) (h' : e.Chance x z' p k) :
    ∃ (T : Prism R.k) (φ : A ⟶ T.R) (b : Badge S T.R), primeMap φ T.star = p ∧
      e.rel b (Z.map φ z) ∧ e.rel ((k*j⁻¹) • b) (Z.map φ z') := by
  obtain ⟨T,φ,hp,h⟩ := h
  obtain ⟨T',ψ,hq,h'⟩ := h'
  obtain ⟨V,a,a',sq,_⟩ := T.extends_prime φ ψ _ (hp.trans hq.symm)
  obtain ⟨b,hb,h⟩ := h.map a
  obtain ⟨c,hc,h'⟩ := h'.map a'
  have hbc : (k*j⁻¹) • b = c := Badge.same <| by
    rw [Badge.smul_inspector,hb,hc,←mul_smul,inv_mul_cancel_right,←x.map_comp,←x.map_comp,sq]
  exact ⟨V,φ ≫ a,b,by rw [primeMap_comp,T.star_eq (primeMap a _),hp],by rwa [Z.map_comp],
    by rwa [hbc,sq,Z.map_comp]⟩

lemma Chance.change (h : e.Chance x z p j) (h' : e.Chance x z p k) : k*j⁻¹ ∈ U := by
  obtain ⟨T,_,_,_,hz,hz'⟩ := h.pair h'
  exact (e.change T.isField _ _ _ _ hz hz').mp rfl

variable {a : S.Actor ⊤ A}

lemma map_actI (φ : A ⟶ B) (ha : a.Fits 0) (x : Inspector S A) :
    (ha.actInspector x).map φ = (ha.map_zero φ).actInspector (x.map φ) := by
  refine Inspector.ext (ha.map_act_zero x.x φ) ?_
  intro C hC ψ i _ _
  change _ * (Actor.close i (Actor.map (φ ≫ ψ) a))⁻¹ =
    _ * (Actor.close i (Actor.map ψ (Actor.map φ a)))⁻¹
  rw [Actor.map_comp]
  rfl

lemma actI_smul (ha : a.Fits 0) (x : Inspector S A) (j : R.JAll) :
    ha.actInspector (j • x) = j • ha.actInspector x :=
  Inspector.ext rfl (fun _ _ _ => by intros; exact mul_assoc ..)

lemma Seen.act [PerfectRing A R.p] (h : e.Seen x z j) (ha : a.Fits 0)
    (v : (S.gd l).arr A) (hv : v.actor = Actor.lower le_top a) (g) :
    e.Seen (ha.actInspector x) (P.act v z g) j := by
  obtain ⟨b,hb,h⟩ := h
  refine ⟨b.act a ha,by rw [Badge.act_inspector,hb,actI_smul],?_⟩
  have va : v = b.arrow a ha l :=
    Reframe.Arrow.ext (g.trans (e.over _ _ h).symm) hv
  subst v
  exact e.act _ _ h _ _

lemma Chance.act (h : e.Chance x z p j) (ha : a.Fits 0)
    (v : (S.gd l).arr A) (hv : v.actor = Actor.lower le_top a) (g) :
    e.Chance (ha.actInspector x) (P.act v z g) p j := by
  obtain ⟨T,φ,hp,h⟩ := h
  refine ⟨T,φ,hp,?_⟩
  rw [map_actI, ← P.act_map]
  refine h.act _ _ ?_ _
  change Actor.map φ v.actor = _
  rw [hv, Actor.lower_map]

variable (e) [Flicker R]

lemma chance_cover (g : (S.forget le_top).app x.x = f.app z) :
    ∃ (B : R.Alg) (φ : A ⟶ B) (J : PrimeSpectrum B → R.JAll),
      IsQuotientMap (primeMap φ) ∧ Continuous J ∧
      ∀ q, e.Chance x z (primeMap φ q) (J q) := by
  obtain ⟨C,hC,a,ha⟩ := exists_perfect_homeomorph R.p A
  obtain ⟨B,hB,c,hf,hs,b,hb,he⟩ := e.lift ((S.atlas ⊤).map a x.x) (Z.map a z) (by
    rw [Space.Hom.naturality,f.naturality,g])
  let φ := a ≫ c
  obtain ⟨J,hJ,hjb⟩ := Flicker.ratio (x.map φ) b (by
    rw [he, Inspector.map_x, Space.map_comp])
  refine ⟨B,φ,J,ha.isQuotientMap.comp (ffQuot hf hs),hJ, fun q => Chance.pull ?_⟩
  obtain ⟨T,d,rfl⟩ := Prism.of_prime q
  refine ⟨T,d,rfl,b.map d,hjb T d,e.map d b _ ?_⟩
  rwa [Z.map_comp]

lemma chance (g : (S.forget le_top).app x.x = f.app z) (p) :
    ∃ j, e.Chance x z p j := by
  obtain ⟨_,_,_,hs,_,h⟩ := e.chance_cover g
  obtain ⟨q,rfl⟩ := hs.surjective p
  exact ⟨_, h q⟩

end Detect
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
