module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual.Skate
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.LedgerCubic
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Signed horizontal prices

Along a plain increment, the source receipt always extends by
ordinary union to a target receipt. This compatibility reduces the
horizontal price to the ordinary one (no common receipt across
the cube is needed).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual

open PIT Supply Pond Fire Filter
open scoped Ac

variable {I σ H : Type} [AddCommGroup H] {M : Machine I} {p : Lamps M}
  {s : Station I} {O : Orchard σ} {q : Annual s p O H}
variable {m : I → Marker}

section
variable {N C : Ac.{0}} [Tensor N] {F : AF N C} (R : Active F)
variable {X X' Y Z Z' : N}
-- Amplify a square through passive plug.
private theorem feed {u : Mor (F X) (F X')} {v : Mor (F Z) (F Z')}
    {f : Mor (X ⊗ₒ Y) Z} {f' : Mor (X' ⊗ₒ Y) Z'}
    (sq : R.wr u Y ≫ₐ F.map f' = F.map f ≫ₐ v)
    {D} (x : Mor D (Y ⊗ₒ D)) :
    R.wr u D ≫ₐ F.map (Palet.plug x f') =
      F.map (Palet.plug x f) ≫ₐ R.wr v D := by
  have a :
      R.wr u (Y ⊗ₒ D) ≫ₐ F.map (tAssoc ..).inv =
      F.map (tAssoc ..).inv ≫ₐ R.wr (R.wr u Y) D := by
    apply (F.map_isIso (tAssoc ..).hom_isIso).cancel_left.mp
    rw [← raₐ% R.wr_assoc, ← F.map_seq, ← raₐ% F.map_seq]
    simp
  have b := congrArg (R.wr · D) sq
  simp only [R.wr_seq,R.wr_passive] at b
  simp only [Palet.plug,F.map_seq,Mor.seq_assoc]
  rw [raₐ% R.wr_natural, raₐ% a, b]

private def left {A} (h : Mor (A ⊗ₒ X) X') (g : Mor (F (tUnit N)) (F A)) :=
  F.map (tLUnit _).inv ≫ₐ R.wr g X ≫ₐ F.map h

private theorem feed_coin {A} (g : Mor (F (tUnit N)) (F A))
    {h : Mor (A ⊗ₒ X) X'} {k : Mor (A ⊗ₒ Z) Z'}
    {f : Mor (X ⊗ₒ Y) Z} {f' : Mor (X' ⊗ₒ Y) Z'}
    (sq : h ▷ₐ Y ≫ₐ f' = (tAssoc ..).hom ≫ₐ A ◁ₐ f ≫ₐ k) :
    R.wr (left R h g) Y ≫ₐ F.map f' =
      F.map f ≫ₐ left R k g := by
  have e : (tLUnit X).inv ▷ₐ Y ≫ₐ (tAssoc ..).hom ≫ₐ _ ◁ₐ f =
      f ≫ₐ (tLUnit Z).inv := by strings
  simp only [left,R.wr_seq,R.wr_passive,Mor.seq_assoc]
  rw [← F.map_seq,sq,F.map_seq,F.map_seq,raₐ% R.wr_assoc,raₐ% R.wr_natural]
  simp only [← raₐ% F.map_seq,e]

end

section
variable {i : I} {X X' Y Z Z' A : Tokens} (g : EntryCoin M i A)

private theorem put_left (h : CatWords X A X') :
    put M i X A X' g =
      left (M.bench i).A ((M.book i).mul A X X') g := by
  have e : (tRUnit (M.V i X)).inv ≫ₐ (tBraid ..).hom = (tLUnit _).inv := by strings
  have v : (M.book i).Valid X' := valid_inventory ..
  rw [put, v.braid h le_rfl, (M.bench i).F.map_seq,raₐ% (M.bench i).A.wl_braid,
    ← raₐ% (M.bench i).F.map_seq, e]
  rfl

theorem put_plug
    (hu : CatWords X A X') (hv : CatWords Z A Z')
    (hf : CatWords X Y Z) (hf' : CatWords X' Y Z')
    (x : Spigot (M.V i Y)) :
    (p i).eye.active.wr ((p i).eye.map (put M i X A X' g)) x.carrier ≫ₐ
      (p i).eval.map (Palet.plug x.val ((M.book i).mul X' Y Z')) =
      (p i).eval.map (Palet.plug x.val ((M.book i).mul X Y Z)) ≫ₐ
        (p i).eye.active.wr ((p i).eye.map (put M i Z A Z' g)) x.carrier := by
  have v : (M.book i).Valid Z' := valid_inventory ..
  rw [put_left _ hu, put_left _ hv]
  have d := congrArg (p i).eye.map <| feed _ (feed_coin (M.bench i).A g
    (v.assoc hu.symm hf' hf hv.symm le_rfl)) x.val
  simp only [Bench.Eye.map_seq,Bench.Eye.map_wr] at d
  exact d

end

section
variable {i : I} {r : Slip M i} {A Y : Tokens}

def extend (r : Slip M i) (Y : Tokens) : Slip M i :=
  ⟨r.root ∪ Y,r.rest,r.fee⟩

theorem extend_valid (v : r.Valid A) (d : Disjoint A Y) (h : Y.Plain) :
    (extend r Y).Valid (A ∪ Y) := by
  have s := v.principal.subset
  have d' : Disjoint r.root Y := d.mono_left s
  refine ⟨⟨Finset.union_subset_union s le_rfl, Finset.forall_mem_union.mpr
     ⟨v.principal.plain,h⟩, ?_, ?_⟩, ?_, v.mint⟩
  · dsimp only [extend]
    rw [Tokens.width_union d',Tokens.width_union d,v.principal.width]
  · intro t a k l e
    apply Finset.mem_union.mpr
    exact (Finset.mem_union.mp a).imp_left fun b => v.principal.marks t b k l e
  · dsimp only [extend]
    rw [v.rest]
    ext t
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun ⟨a,n⟩ => ⟨Or.inl a,not_or.mpr ⟨n,Finset.disjoint_left.mp d a⟩⟩,
      fun ⟨b,n⟩ => ⟨b.resolve_right (not_or.mp n).2,(not_or.mp n).1⟩⟩

theorem valid_cat (v : r.Valid A) : CatWords r.root r.rest A := by
  rw [v.rest]
  exact ⟨Finset.disjoint_sdiff,Finset.union_sdiff_of_subset v.principal.subset⟩
end

variable {A Y B : I → Tokens} {h j : H} {r t : ∀ i, Slip M i} {x : Button M Y}

abbrev plus (r : ∀ i, Slip M i) (Y : I → Tokens) := fun i => extend (r i) (Y i)

def runners (p : Lamps M) (x : Button M Y) (A B : I → Tokens) :
    Arrow p (fun i => M.V i (A i) ⊗ₒ (x i).carrier) (fun i => M.V i (B i) ⊗ₒ (x i).carrier) :=
  fun i => (p i).eval.map (Palet.plug (x i).val ((M.book i).mul (A i) _ (B i)))

def glide (q : Annual s p O H) (x : Button M Y) (h j : H)
    (A B : I → Tokens) (a c : O.Fee) (i : I) :=
  (q.G i).fee (x i) (q.polar h A a i) ((M.book i).mul (A i) (Y i) (B i))
    (q.polar (h+j) B c i)

namespace Signed

variable (z : q.Signed h A m r) (l : Later s A Y B m)
include z l

theorem later :
    Later s (roots r) Y (roots (plus r Y)) m :=
  ⟨⟨(l.1.disj.and z.root_sub).mono fun _ e => e.1.mono_left e.2, l.1.before⟩,
    Eventually.of_forall fun _ => rfl⟩

theorem onward (y : ∀ᶠ i in s.U.f, (Y i).Plain) (u : q.Signed j B m t) :
    q.Signed j B m (plus r Y) := by
  apply u.replace
  filter_upwards [l.1.disj,l.2,y,z.receipt] with i d e p v
  rw [e]
  exact extend_valid v d p

theorem toll (u : q.Signed (h+j) B m (plus r Y)) (v : q.Rink)
    (rank : RankOne M s.U fun i => (x i).carrier)
    {a c} (ha : O.Valid a) (hc : O.Valid c) :
    (q.cash m).exch (q.glide x h j A B a c) =
      (q.cash m).exch (q.cost x j h (roots r) (roots (plus r Y)) a c) := by
  refine square_raw (z.dense.amplify v.good rank) v.toReady ((u.tall v hc).amplify v.good)
    ((z.pull v ha).amplify v.good rank) ((u.pull v hc).amplify v.good rank)
    (h := runners p x A B) (h' := runners p x (roots r) (roots (plus r Y))) ?_
  filter_upwards [l.1.disj,(z.later l).1.disj,l.2,z.receipt,u.receipt]
    with i d d' e v u
  exact put_plug (r i).fee (valid_cat v) (valid_cat (r := plus r Y i) u) ⟨d',rfl⟩ ⟨d,e.symm⟩ _

theorem work {τ} {P : Orchard τ} {R : P.Road O} {e : P.Note}
    (y : ∀ᶠ i in s.U.f, (Y i).Plain) (u : q.Signed (h+j) B m t) (v : q.Rink)
    (k : q.Earns x j (R.pull e.a)) :
    Works q.shop (R.yard ⊤ ⊤) (q.cash m) x (fun i => (M.book i).mul (A i) (Y i) (B i))
      (q.z h A) (q.z (h+j) B) (q.polar h A) (q.polar (h+j) B) (some e) := by
  have h₂ := z.onward l y u
  have h₁ := (k.clears _ _ _ _ (z.post v.lax) (h₂.post v.lax) (z.later l)).works
  erw [z.shape,h₂.shape,Works] at h₁
  erw [Works]
  constructor
  · intro a c leap ha hc
    rw [Cash.pays_iff]
    exact (z.toll l h₂ v k.rank ha.valid hc.valid).trans
      ((q.cash m).pays_iff.mp (h₁.carry a c leap ha hc))
  · intro a c w leap hw ha hc
    rw [Cash.min_iff]
    exact le_trans ((q.cash m).min_iff.mp (h₁.mono a c w leap hw ha hc))
      (z.toll l h₂ v k.rank ha.tick.valid hc.tick'.valid).ge

end Signed
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual
