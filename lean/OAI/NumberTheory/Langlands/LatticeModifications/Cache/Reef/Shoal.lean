module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Radar
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fat
import OAI.NumberTheory.Langlands.DelayedPrice.Delay

/-!
# Mooring by radar

Given a fat dry row and solution of the mooring problem on each
sufficiently high radar frequency, there is a solution at the
original category.

The family of wet targets is bulk since radar detects bulk.
Use it for the dry target in a provisional solution, with dry
cash maps obtained by packing wet ones. By the mooring uniqueness
lemma there is agreement with the given solution on high
frequencies, detected already via maps on source. Thus they agree
by fatness, giving a solution with the originally given dry row.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open _root_.CategoryTheory DG BUP Filter

set_option autoImplicit false

variable {L : Type} {W : UFrame L} {C : L → DGCat.{0}} [∀ i, Stable (C i)]
variable {K : BUP W C}
variable {p q : L → Prop}

def Shoal {M : Type} (r : Row M K.cat.Obj)
    (rs : ∀ i, p i → Row M (C i).Obj)
    (m : K.Moor p (fun i a => (rs i a).src) r.src) : Prop :=
  ∃ (d : L → Prop) (l : ∀ᶠ i in W.f, d i) (g : ∀ i, d i → p i),
    Buoyed r (fun i a => rs i (g i a)) (trim m l g)

/-- For metals with specified prices, bulk is closed under eventual
isomorphisms. -/
private lemma bulk_change {s : BUP.Series W C} {x y : ∀ i, (C i).Obj}
    (b : s.Bulk x) (e : ∀ᶠ i in W.f, Nonempty (x i ≅ y i)) :
    s.Bulk y := by
  obtain ⟨⟨a,c,h⟩,k,t⟩ := b
  refine ⟨⟨a,c,(h.and e).mono fun i ⟨⟨u,v⟩,⟨j⟩⟩ =>
    ⟨(s.d i).base.high_iso u j,(s.d i).base.low_iso v j⟩⟩,
    k,(t.and e).mono fun i ⟨v,⟨j⟩⟩ => ((s.d i).mass_iso j).symm.trans_le v⟩

variable {N : L → Metal} {Pt : Type} {high : Filter Pt} (s : Radar K N high)
    {M : Type} {r : Row M K.cat.Obj}
    {rs : ∀ i, p i → Row M (C i).Obj}
    {m : K.Moor p (fun i a => (rs i a).src) r.src}

variable (b : ∀ᶠ t in high,
    Shoal (r.map (s.read t)) (fun i a => (rs i a).map (s.wet t i)) ((s.ferry t).sail m))
include b

private lemma target_keel :
    ∃ (Y : K.cat.Obj), Nonempty (K.Moor p (fun i a => (rs i a).tgt) Y) := by
  classical
  let x i := if a : p i then (rs i a).tgt else m.keel.1 i
  let w i (a : p i) : x i ≅ (rs i a).tgt := eqToIso (dite_eq_left a)
  have bx : K.Bulk x := by
    apply s.bulk
    filter_upwards [b] with t bt
    obtain ⟨d,l,g,n,-⟩ := bt
    refine bulk_change n.keel.2 ?_
    filter_upwards [l] with i a
    exact ⟨n.wet i a ≪≫ (s.wet t i).mapIso (w i (g i a)).symm⟩
  exact ⟨_,⟨m.large,⟨x,bx⟩,w,Iso.refl _⟩⟩

theorem Radar.buoyed [GeneralizedBooleanAlgebra M] {Ω : M}
    (fat : s.scan.Fat Ω r) :
    Buoyed r rs m := by
  -- Provisional solution
  obtain ⟨Y,⟨n⟩⟩ := target_keel s b
  choose f h w using fun μ =>
    m.haul n (fun i (_ : p i) a _ => (rs i a).cash μ)
  let r' : Row M K.cat.Obj := ⟨r.src,Y,f⟩
  have b' : Buoyed r' rs m :=
    ⟨n,fun μ => ⟨h μ,.of_forall fun i a => w μ i a a a⟩⟩
  -- Agreement on radar
  have v : ∀ᶠ t in high, (r.map (s.read t)).Visa (r'.map (s.read t))
      ((s.read t).map (𝟙 _)) := by
    filter_upwards [b] with t bt
    obtain ⟨d,l,g,a⟩ := bt
    have a' := (b'.sail (s.ferry t)).restrict l g
    rw [(s.read t).map_id]
    exact a.compare a' s.tank l (fun _ _ _ _ => Iso.refl _)
      (Iso.refl _) (trim _ l g).straight
      (.of_forall fun _ _ _ _ => Moor.Haul.sees_straight ..)
  have fat' : s.scan.Fat Ω r' := (v.and fat).mono fun _ ⟨⟨e,_⟩,ct⟩ => ct.iso e
  -- Thus agreement
  obtain ⟨e,he⟩ := s.good.visa fat fat' (𝟙 _) v
  refine b'.pull e (fun _ _ => Iso.refl _) (labelHaul m.straight he.symm) ?_
  exact .of_forall fun _ _ => Moor.Haul.sees_straight ..

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
