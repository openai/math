module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Peer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Arsenal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Signed tests specialize to ordinary ones

The needed receipt for a plain word is obtained using denomination zero.
No asymptotic equivalence of receipts is needed for this direction.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {i : I} {p : Lamps M}
variable {A : Tokens}

/-- Settle using denomination zero. -/
def Slip.ordinary (M : Machine I) (i : I) (A : Tokens) : Slip M i where
  root := A
  rest := ∅
  fee := (M.bench i).F.map (M.book i).unit

lemma Slip.valid_ordinary (hA : A.Plain) : (ordinary M i A).Valid A := by
  refine ⟨⟨Finset.Subset.refl _,hA,rfl,fun _ h _ _ _ => h⟩, ?_, Or.inr ⟨rfl,?_⟩⟩
  · change ∅ = A \ A; simp
  · change ((M.bench i).F.map (M.book i).unit).IsIso
    exact (M.bench i).F.map_isIso
      ((castArrow_arrowEq rfl (congrArg (M.R i).v deg_empty.symm) _).isIso
        (M.R i).unit.hom_isIso)

private lemma runit :
    M.V i A ◁ₐ (M.book i).unit ≫ₐ (M.book i).mul A ∅ A = (tRUnit _).hom := by
  let r := M.R i
  let x := deg A
  have u (y : Grade) (hy : y = 0) (h : x + y = x) :
      r.v x ◁ₐ castArrow rfl (congrArg r.v hy.symm) r.unit.hom ≫ₐ r.mul h = (tRUnit _).hom := by
    subst y
    exact r.runit _
  have e : deg A + deg ∅ = deg A := by rw [deg_empty, add_zero]
  simp only [Machine.V, Machine.book, Graded.book, dite_eq_left e]
  exact u _ deg_empty e

lemma Slip.map_ordinary (M : Machine I) (i : I) (A : Tokens) :
    (ordinary M i A).map A = aid _ := by
  unfold map put ordinary
  dsimp only
  rw [Active.wl_passive, ← AF.map_seq, runit, ← AF.map_seq, IsoA.inv_hom, AF.map_aid]

lemma Plate.signed_ordinary (P : Plate p) (i) (A) :
    P.signed i A (.ordinary M i A) = P.cut i A := by
  rw [signed, Slip.map_ordinary]
  dsimp only [Slip.ordinary]
  rw [Bench.Eye.map_aid, Mor.aid_push]

lemma Plate.signedWr_ordinary (P : Plate p) (i) (A) (E) :
    P.signedWr i A (.ordinary M i A) E = P.wr i A E := by
  rw [signedWr, signed_ordinary]
  rfl

variable {s : Station I} {A : I → Tokens} {m : I → Marker}

lemma Auth.ordinary (h : ∀ᶠ i in s.U.f, (A i).Plain) :
    Auth s A (fun i => .ordinary M i (A i)) :=
  h.mono fun _ hi => Slip.valid_ordinary hi

variable {E : Battery M}

lemma Op.ofStep_spin {Y} (f : StepOp Y E) (p : Lamps M) (i) (A B) :
    (ofStep f).spin p i A B = f.spin p i A B := by
  unfold spin act val ofStep StepOp.spin StepOp.act Insert.one
  rw [Active.wl_passive, ← AF.map_seq, Bench.Eye.map_passive]

variable {scopeY : Range I} {x : Qty}

lemma SignedPay.ordinary {P Q : Plate p} {Y} {f : StepOp Y E}
    (h : SignedPay s scopeY x P Q (Op.ofStep f))
    (q : ∀ᶠ i in s.U.f, (Y i).Plain)
    (mark : OrdMark s x A m) (scope : scopeY A) (fits : Fits s A m Y) :
    Ble s p m
      (fun i => f.push P i (A i) (A i ∪ Y i))
      (fun i => Q.wr i (A i ∪ Y i) (E i)) := by
  have plain := (mark.plain.and q).mono fun _ hi => hi.1.union hi.2
  simpa only [StepOp.push, Op.ofStep_spin, Plate.signedWr_ordinary] using
    h A m mark.toMark scope fits _ _ (Auth.ordinary mark.plain) (Auth.ordinary plain)

variable {n : ℕ} {Y : Fin n → I → Tokens}

lemma Quiet.fill (q : Quiet s Y) (v : Vtx n) :
    ∀ᶠ i in s.U.f, (fill Y v i).Plain := by
  filter_upwards [eventually_all.2 q] with i hi
  intro t ht
  obtain ⟨j,-,hj⟩ := Finset.mem_biUnion.mp ht
  exact hi j _ hj

lemma SignedKS.ordinary {P Q : Vtx n → Plate p} {f : ∀ j, StepOp (Y j) E}
    (h : SignedKS s scopeY x P Q (fun j => Op.ofStep (f j)))
    (q : Quiet s Y)
    (mark : OrdMark s x A m) (scope : scopeY A) (fits : Fits s A m (full Y)) (k : ℕ) :
    Small s p m (fun i => tooth f P Q i (fun v => A i ∪ fill Y v i) k) := by
  simpa only [toothSigned, Op.ofStep_spin, Plate.signedWr_ordinary] using!
    h A m mark.toMark scope fits
      (fun i v => .ordinary M i (A i ∪ fill Y v i))
      (fun v => Auth.ordinary ((mark.plain.and (q.fill v)).mono fun _ hi => hi.1.union hi.2))
      k

/-- Scope-restricted walks. -/
structure Footlights [AddCommGroup D] (s : Station I) (scopeY : Qty → Range I)
    (d : Duplex p D) (h : Heading D ι) (w : Qty) (b : D)
    (f : ∀ j, StepOp (Y j) E) : Prop where
  plain : Quiet s Y
  raises : d.Raises w b
  pay {x a} : d.zone x a → ∀ j c A m, OrdMark s x A m → scopeY x A → Fits s A m (Y j) →
    Ble s p m
      (fun i => (f j).push (d.cut a c) i (A i) (A i ∪ Y j i))
      (fun i => (d.cut (a+b) c).wr i (A i ∪ Y j i) (E i))
  cube (x a) :
    (∀ v : Vtx n, h.live (x + level v • w) (a + level v • b)) →
    ∀ A m, OrdMark s x A m → scopeY x A → Fits s A m (full Y) →
    ∀ k, Small s p m (fun i =>
      tooth f (fun v => d.hi (a + level v • b)) (fun v => d.lo (a + level v • b))
        i (fun v => A i ∪ fill Y v i) k)

lemma RunsFee.footlights [AddCommGroup D] {d : Duplex p D} {h : Heading D ι} {w b}
    {f : ∀ j, StepOp (Y j) E} (q : Quiet s Y)
    (r : RunsFee s scopeY d h w b (fun j => Op.ofStep (f j))) :
    Footlights s (fun _ => scopeY) d h w b f :=
  ⟨q,r.raises,fun hx j c _ _ => (r.pay hx j c).ordinary (q j),
    fun x a live _ _ => (r.cube x a live).ordinary q⟩

/-- Exact-width open contexts. -/
def Station.Fixed (s : Station I) (x : Qty) (A : I → Tokens) :=
  s.Open A ∧ ∀ᶠ i in s.U.f, (A i).width = x

lemma Near.precise (hp : 0 ≤ s.pad) (hx : s.F.supports x)
    {y} (e : ∀ᶠ i in s.U.f, y i = x) : Near s y x := by
  refine ⟨hx, e.mono (fun _ ei => ei.symm ▸ hx),
    e.mono (fun _ ei => ei.ge), ?_⟩
  intro c ε hε
  filter_upwards [e] with i ei
  rw [ei]
  exact le_trans (le_add_of_nonneg_right hp) (le_add_of_nonneg_right hε.le)

variable {R : I → Tokens}

lemma Station.Adjusted.sample_fixed (hs : s.Adjusted)
    (hR : Usage s.U s.K s.F (openLane I) R) (hx : s.F.White x) :
    ∃ A m, OrdMark s x A m ∧ s.Fixed x A ∧ Fits s A m R := by
  obtain ⟨l,hl⟩ := hs.stock.has_heading
  have role : HasRole s.U (openLane I) :=
    ⟨0,Eventually.of_forall fun _ => trivial⟩
  obtain ⟨A,m,hA,h⟩ := hl.leading.plainRefill role hR.spare.batchSpare hR.valid s.batch
    (Wallet.const hl.leading.1 hx.supports) (Eventually.of_forall fun _ => hx.nonneg)
  have e : ∀ᶠ i in s.U.f, (A i).width = x := h.mono fun _ hi => hi.2.2.2.1
  exact ⟨A,m, { white := hx
                width := Near.precise hs.pad hx.supports e
                allowed := hA.toAllowed
                marked := h.mono fun _ hi => ⟨hi.2.2.2.2.1,hi.1.1⟩
                gate := h.mono fun _ hi _ => hi.2.1
                trim := hs.trim _ hA.spare.roleSpare
                plain := h.mono fun _ hi => hi.2.2.1 },
          ⟨⟨hA.spare.roleSpare, hA.regular⟩, e⟩,
          ⟨h.mono (fun _ hi => hi.2.2.2.2.2.disjoint.symm),
            h.mono fun _ hi =>
              hi.2.2.2.2.2.mono (Finset.Subset.refl _) hi.2.2.2.2.1.subset⟩⟩

lemma Fits.narrow {A m B} (h : Fits s A m R) (sub : ∀ᶠ i in s.U.f, B i ⊆ R i) :
    Fits s A m B :=
  ⟨(h.disj.and sub).mono (fun _ hi => hi.1.mono_right hi.2),
    (h.before.and sub).mono (fun _ hi => hi.1.mono hi.2 (Finset.Subset.refl _))⟩

variable [AddCommGroup D] {d : Duplex p D} {h : Heading D ι} {w : Qty} {b : D}
variable {f : ∀ j, StepOp (Y j) E}

lemma RunsFee.fixed (q : Quiet s Y)
    (r : RunsFee s s.Open d h w b (fun j => Op.ofStep (f j))) :
    Footlights s s.Fixed d h w b f :=
  ⟨q,r.raises,fun hx j c _ _ hm hs => (r.footlights q).pay hx j c _ _ hm hs.1,
    fun x a live _ _ hm hs => (r.footlights q).cube x a live _ _ hm hs.1⟩

lemma Footlights.one (hs : s.Adjusted) (rates : d.Rates s h)
    (hu : Usage s.U s.K s.F (openLane I) (full Y))
    (r : Footlights s s.Fixed d h w b f) :
    Peer.One s d h w b f := by
  refine ⟨r.raises,fun hx j c => ?_, fun x a live k => ?_⟩
  · obtain ⟨A,m,mark,fix,fits⟩ := hs.sample_fixed hu (rates.white hx)
    have fits' : Fits s A m (Y j) := fits.narrow (Eventually.of_forall fun i t ht =>
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ht⟩)
    exact ⟨A,m,mark,fix.1,fits',r.pay hx j c _ _ mark fix fits'⟩
  · have hx : h.live x a := by simpa [level] using live (fun _ => false)
    obtain ⟨A,m,mark,fix,fits⟩ := hs.sample_fixed hu (rates.white (rates.zone hx))
    exact ⟨A,m,mark,fix.1,fits,r.cube x a live _ _ mark fix fits k⟩

lemma RunsFee.one (hs : s.Adjusted) (rates : d.Rates s h)
    (hu : Usage s.U s.K s.F (openLane I) (full Y)) (q : Quiet s Y)
    (r : RunsFee s s.Open d h w b (fun j => Op.ofStep (f j))) :
    Peer.One s d h w b f :=
  (r.fixed q).one hs rates hu

lemma Duplex.Peer.fixed_iff {fee : Entry I D}
    (peer : d.Peer s h) (hs : s.Adjusted) (rates : d.Rates s h)
    (setup : Schedule.SetUp s fee Y E) :
    Footlights s s.Fixed d h fee.width fee.yaw f ↔
      Quiet s Y ∧ RunsFee s s.Open d h fee.width fee.yaw (fun j => Op.ofStep (f j)) :=
  ⟨fun r => ⟨r.plain,(peer.runs f setup r.plain).mpr (r.one hs rates setup.usage)⟩,
    fun r => r.2.fixed r.1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
