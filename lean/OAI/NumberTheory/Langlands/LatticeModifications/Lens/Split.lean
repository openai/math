module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Closed
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Clasp.Idem
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Crossing retracts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lens

open scoped Ac

open Filter

private lemma retractSq {C : Ac} {X X' Y Y' : C} (a : IsoA X X')
    {d : Mor X Y} {u : Mor Y X} {e : Mor X' Y'} {v : Mor Y' X'}
    (p : u ≫ₐ d = aid _) (q : v ≫ₐ e = aid _)
    (r : (d ≫ₐ u) ≫ₐ a.hom = a.hom ≫ₐ e ≫ₐ v) :
    ∃ b : IsoA Y Y', u ≫ₐ a.hom ≫ₐ e = b.hom ∧
      d ≫ₐ b.hom = a.hom ≫ₐ e ∧ u ≫ₐ a.hom = b.hom ≫ₐ v := by
  let f := u ≫ₐ a.hom ≫ₐ e
  have w : d ≫ₐ f = a.hom ≫ₐ e := by
    dsimp only [f]
    rw [← Mor.seq_assoc,← Mor.seq_assoc,r,Mor.seq_assoc,Mor.seq_assoc,q,Mor.seq_aid]
  have z : u ≫ₐ a.hom = f ≫ₐ v := by
    dsimp [f]
    rw [Mor.seq_assoc,Mor.seq_assoc,← r,Mor.seq_assoc,raₐ% p]
  refine ⟨⟨f,v ≫ₐ a.inv ≫ₐ d,?_,?_⟩,rfl,w,z⟩
  · rw [← Mor.seq_assoc,← z,Mor.seq_assoc,raₐ% IsoA.hom_inv,p]
  · rw [Mor.seq_assoc,Mor.seq_assoc,w,raₐ% IsoA.inv_hom,q]

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
  {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
  {X Y : B.N} {X' Y' : ∀ i, (B' i).N} (L : Lens e U e')
variable {L} {d : Mor X Y} {u : Mor Y X}
  {d' : ∀ i, Mor (X' i) (Y' i)} {u' : ∀ i, Mor (Y' i) (X' i)}

lemma Closed.retract (h : L.Closed) (x : L.Cross X X')
    (p : u ≫ₐ d = aid _) (q : ∀ᶠ i in U.f, u' i ≫ₐ d' i = aid _)
    (r : L.Pas x x (d ≫ₐ u) (fun i => d' i ≫ₐ u' i)) :
    ∃ y : L.Cross Y Y', L.Pas x y d d' ∧ L.Pas y x u u' := by
  let P := Heart.plan U H'
  let c := L.clasp x
  let g i := (e' i).eval.map (d' i)
  let v i := (e' i).eval.map (u' i)
  have q' : ∀ᶠ i in U.f, v i ≫ₐ g i = aid _ :=
    q.mono fun i hi => by unfold v g; rw [← AF.map_seq,hi,AF.map_aid]
  have ok : P.ok (fun i => (e' i).eval (Y' i)) := by
    obtain ⟨t,ht⟩ := c.ok
    refine ⟨t,(ht.and q').mono fun i hi => le_trans ((len _).monic_le (f := v i) ?_) hi.1⟩
    apply Mor.Monic.of_seq (g := g i)
    rw [hi.2]
    exact (Mor.IsIso.aid _).monic
  let Z := P.obj _ ok
  rw [pas_iff_clasp,Heart.Clasp.rel_iff] at r
  obtain ⟨b,t,s,k⟩ := retractSq c.iso (d := L.E.map (e.eval.map d)) (u :=
    L.E.map (e.eval.map u)) (e := P.map c.obj Z g) (v := P.map Z c.obj v)
    (by rw [← AF.map_seq,← AF.map_seq,p,AF.map_aid,AF.map_aid])
    (by erw [← P.map_seq,← P.map_aid]; exact P.map_congr_ae _ _ q')
    (by erw [← P.map_seq]; simpa only [AF.map_seq] using! r)
  obtain ⟨y,hy⟩ := h.one x u d' ⟨ok,b⟩ t
  exact ⟨y, by rw [pas_iff_clasp,hy,Heart.Clasp.rel_iff]; exact s,
    by rw [pas_iff_clasp,hy,Heart.Clasp.rel_iff]; exact k⟩

omit [Serre.Available.{0}] in
private lemma retractImage (e : B.Eye H) (p : u ≫ₐ d = aid _) :
    let f := e.eval.map (d ≫ₐ u)
    f ≫ₐ f = f ∧ f.range = (e.eval.map u).range ∧ f.ker = (e.eval.map d).ker := by
  dsimp only
  rw [AF.map_seq]
  have h : e.eval.map u ≫ₐ e.eval.map d = aid _ := by rw [← AF.map_seq,p,AF.map_aid]
  have i := h.symm ▸ (Mor.IsIso.aid (e.eval Y))
  exact ⟨by rw [Mor.seq_assoc,raₐ% h],
    (Mor.Epic.of_seq i.epic).range_seq _, (Mor.Monic.of_seq i.monic).ker_seq _⟩

lemma Closed.split (h : L.Closed) (x : L.Cross X X')
    (p : u ≫ₐ d = aid _) (q : ∀ᶠ i in U.f, u' i ≫ₐ d' i = aid _)
    {r k}
    (a : (L.clasp x).Tints (e.eval.map u).range r)
    (b : (L.clasp x).Tints (e.eval.map d).ker k)
    (c : ∀ᶠ i in U.f,
      let ri := ((e' i).eval.map (u' i)).range
      let ki := ((e' i).eval.map (d' i)).ker
      (r i ≤ ri ∧ k i ≤ ki) ∨ (ri ≤ r i ∧ ki ≤ k i)) :
    ∃ y : L.Cross Y Y', L.Pas x y d d' ∧ L.Pas y x u u' := by
  apply h.retract x p q
  rw [pas_iff_clasp]
  rw [← (retractImage e p).2.1] at a
  rw [← (retractImage e p).2.2] at b
  refine Heart.Clasp.rel_idem L.scales.exact (retractImage e p).1
    (q.mono fun i hi => (retractImage _ hi).1) a b ?_
  filter_upwards [q,c] with i qi ci
  rw [(retractImage _ qi).2.1,(retractImage _ qi).2.2]
  exact ci

end OAI.NumberTheory.Langlands.LatticeModifications.Lens
