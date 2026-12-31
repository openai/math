module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Sleeve
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard.Safety
import OAI.NumberTheory.Langlands.Length.LengthBipro
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Contrast

/-!
# Guarding a legacy edict

Useful when we keep its leases but have more specializations that must verify
every primitive. We may veto some motions, e.g. if not earning at an
endpoint reading.
-/

open OAI.CategoryTheory.Langlands

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable {I D ι : Type} {M : Machine I}

/-- An extra test on motions. -/
structure Ballot (M : Machine I) (D : Type) where
  allows {n : ℕ} : Entry I D → Motion M n → Prop

/-- A restricted edition. The new guard need not syntactically keep the old one. -/
@[instance_reducible]
def Edict.poll (e : Edict M D ι) (g : Guard M) (b : Ballot M D) :
    Edict M D ι :=
  { e with
    guard := g
    motion := fun t q => e.motion t q ∧ b.allows t q }

variable [AddCommGroup D] {e : Edict M D ι} (g : Guard M) (b : Ballot M D)

lemma Edict.Basic.poll (h : e.Basic)
    (G : ∀ᶠ i in e.st.U.f, g.Coherent i ∧ g.SafeRank i) :
    (e.poll g b).Basic :=
  { h with guard := G }

namespace Edict

lemma ok_poll_iff {x} :
    (e.poll g b).loom.OK x ↔ e.loom.OK x :=
  ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.1,h.2⟩⟩

structure Restricts (e : Edict M D ι) (g : Guard M) : Prop where
  guard {p q} (f : MX M p q) : g.OK e.st.U f → e.guard.OK e.st.U f


namespace Restricts
variable {g b} (h : e.Restricts g)
include h

lemma legal {p q} {f : MX M p q}
    (a : (e.poll g b).loom.Legal f) : e.loom.Legal f :=
  ⟨a.1,h.guard _ a.2⟩

lemma candidate {n} {c : Convoy M D n}
    (a : (e.poll g b).loom.Candidate c) : e.loom.Candidate c where
  ok s := (ok_poll_iff _ _).mp (a.ok s)
  motion m p := (a.motion m p).1
  sound := a.sound
  legal i := h.legal (a.legal i)

lemma inv {k x y f}
    (a : (e.poll g b).program.inv k x y f) :
    e.program.inv k x y f := by
  refine ⟨?_,h.legal a.2⟩
  cases a.1 with
  | static i j => exact .static i j
  | convoy c r i => exact .convoy c (h.candidate r) i
  | extra w =>
    cases w with
    | shot t => exact .extra (.shot t)
    | relief t => exact .extra (.relief t)

lemma go {k x y f} (a : (e.poll g b).program.Go k x y f) :
    e.program.Go k x y f := by
  induction a with
  | invited r => exact .invited (h.inv r)
  | soft _ i => exact .soft i
  | id => exact .id _
  | zero r => exact .zero r
  | add _ _ i j => exact .add i j
  | smul c _ i => exact .smul c i
  | seq r _ _ i j => exact .seq ((ok_poll_iff _ _).mp r) i j
  | wl p q r _ i =>
    exact .wl ((ok_poll_iff _ _).mp p) ((ok_poll_iff _ _).mp q) ((ok_poll_iff _ _).mp r) i


lemma cube {n} {X : Board M D n} (a : (e.poll g b).program.cube X) :
    e.program.cube X := by
  rcases a with x | ⟨c,y,rfl⟩ | x
  · exact .inl x
  · exact .inr (.inl ⟨c,h.candidate y,rfl⟩)
  · exact .inr (.inr x)

lemma runs {n} {X : Board M D n} (a : (e.poll g b).program.Runs X) :
    e.program.Runs X where
  ok v := (ok_poll_iff _ _).mp (a.ok v)
  go i := h.go (a.go i)
  comm := a.comm

lemma launch {l : Launch M D} {x y} (a : l.OK (e.poll g b) x y) :
    l.OK e x y where
  sound := a.sound
  width := a.width
  usage := a.usage
  support i := a.support i
  guard i := h.guard _ (a.guard i)
  motion q w := (a.motion q w).1

lemma starts {l : Launch M D} (a : ∃ x y, l.OK (e.poll g b) x y) :
    ∃ x y, l.OK e x y :=
  let ⟨x,y,u⟩ := a
  ⟨x,y,h.launch u⟩

lemma preserves {p : Passage M D} (a : p.Valid e) :
    p.Valid (e.poll g b) where
  growth x y f i j t u k := a.growth x y f i j t u (h.guard _ k)
  go x _ _ _ _ i j k t u l m r := a.go x i j k ((ok_poll_iff _ _).mp t) ((ok_poll_iff _ _).mp u) l m (h.go r)
  launch l x i := a.launch l x (h.starts i)

lemma checks {o : Office M D} (a : o.Checks e) :
    o.Checks (e.poll g b) where
  primitive X x r i := a.primitive X x (h.runs r) (h.cube i)
  launch l x i := a.launch l x (h.starts i)

lemma laws {o : Office M D} (a : o.Laws e) :
    o.Laws (e.poll g b) where
  full := a.full
  rules := a.rules
  valid := h.preserves a.valid
  toChecks := h.checks a.toChecks

end Restricts
end Edict
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

end
end

/-! # Coherent and rich paper -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open PIT
open scoped Ac

namespace Paper

variable {I : Type} {M : Machine I} (p : Paper M.R) (i : I)

lemma safe {X Y} {a : (M.bench i).Arr X Y}
    (h : (p.ink i).ok a) : p.guard.Safe i a :=
  (p.ink i).legal_pure h

lemma coherent
    (sm : ∀ (X : M.N i) (q : ℚ), (p.ink i).ok (q • aid ((M.bench i).F X))) :
    p.guard.Coherent i where
  id X := p.safe i ((p.ink i).id _)
  assoc _ _ _ := ⟨p.safe i ((p.ink i).assoc ..),p.safe i ((p.ink i).assoc_inv ..)⟩
  left _ := ⟨p.safe i ((p.ink i).lunit _),p.safe i ((p.ink i).lunit_inv _)⟩
  right _ := ⟨p.safe i ((p.ink i).runit _),p.safe i ((p.ink i).runit_inv _)⟩
  braid _ _ := ⟨p.safe i ((p.ink i).braid ..),p.safe i ((p.ink i).braid_inv ..)⟩
  zero _ _ _ := (p.ink i).legal_zero
  add := Ink.Legal.add
  smul {g X Y a} h q := by
    obtain ⟨u,r,o⟩ := h
    refine ⟨Car.mk (q • u.arr),?_,?_⟩
    · unfold Coat.Rep at *
      replace r := congrArg Car.arr r
      apply Car.ext
      change (q • a.arr) ≫ₐ _ = (q • u.arr) ≫ₐ _
      rw [Mor.qsmul_seq,Mor.qsmul_seq]
      exact congrArg _ r
    · simpa using (p.ink i).seq (sm X q) o
  seq := Ink.Legal.thenTo
  whisk := Ink.Legal.whiskL

private lemma sums (v : (p.ink i).Adder) {J : Type} [Fintype J] (A : J → M.N i) :
    ∃ s : BiproData A, (∀ j, (p.ink i).ok ((M.bench i).F.map (s.incl j))) ∧
      (∀ j, (p.ink i).ok ((M.bench i).F.map (s.proj j))) := by
  let n := Fidx.fin (Fintype.card J)
  let e : J ≃ n := Fintype.equivFin J
  obtain ⟨B,rfl⟩ : ∃ B : n → _, A = B ∘ e := ⟨A ∘ e.symm, by ext j; simp⟩
  exact ⟨(v.sum _ B).reindex e, fun j => v.incl n B (e j), fun j => v.proj n B (e j)⟩

private lemma rank {b : Bench} {H : Heart} (e : b.Eye H)
    {J : Type} [Fintype J] {A : J → b.N} (s : BiproData A) :
    b.rank s.obj = ∑ j, b.rank (A j) := by
  apply mul_left_cancel₀ e.scale_pos.ne'
  rw [← e.len_eval]
  refine ((len _).iso ((e.eval.mapBipro s).iso)).trans ?_
  rw [Length.apply_bipro,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => e.len_eval _

/-- Guard meets also the family-rank requirement (compare Guard.safeRank_any). -/
lemma safeRank {H : Heart} (e : (M.bench i).Eye H)
    (v : (p.ink i).Adder) (c : (p.ink i).toMedium.Clear) :
    p.guard.SafeRank i := by
  intro J _ A B h r bank
  obtain ⟨s,u,d⟩ := sums p i v A
  obtain ⟨t,g,st⟩ := c.iso bank ((rank e s).trans h.symm)
  let F := (M.bench i).F
  refine ⟨fun j => F.map (s.incl j) ≫ₐ t.hom, fun j => t.inv ≫ₐ F.map (s.proj j),
    fun j => ⟨p.safe i ((p.ink i).seq (u j) g.1),((M.bench i).s.supports_passive ..).seq st⟩,
    fun j => ⟨p.safe i ((p.ink i).seq g.2 (d j)),st.inv.seq ((M.bench i).s.supports_passive ..)⟩, ?_, ?_, ?_⟩
  · intro j
    rw [Mor.seq_assoc,t.hom_inv_seq, ← F.map_seq,s.diag,F.map_aid]
  · intro j k h
    rw [Mor.seq_assoc,t.hom_inv_seq, ← F.map_seq,s.off h,F.map_zero]
  · simp only [Mor.seq_assoc,← Mor.seq_sum]
    simp only [← Mor.seq_assoc, ← Mor.sum_seq, ← F.map_seq, ← F.map_sum]
    rw [s.total,F.map_aid,Mor.seq_aid,t.inv_hom]

end Paper
end OAI.NumberTheory.Langlands.LatticeModifications.Coat

end
end

/-!
# Resolve a glimpse by an ordinary directed gap

Split the arrow into a section and a retraction in the medium. The
intermediate image and preimage then wash exactly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac


namespace Wash.Follows

variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
variable {X Y : C} {X' Y' : D} {w : Wash X X'} {v : Wash Y Y'}
variable {f : Mor X Y} {f' : Mor X' Y'} (h : w.Follows v f f')

private lemma push_monic (g : f.Monic) (a) : rk (f.push a) = rk a :=
  (len C).sb_push_monic g _

private lemma pull_epic (g : f.Epic) (b) :
    rk (f.pull b) = rk (⊤ : Sb X) - rk (⊤ : Sb Y) + rk b := by
  have t := f.gap_gc ⊤ b
  rw [Mor.push_top,g.range,gap,gap,top_inf_eq,top_inf_eq] at t
  linarith

include h

lemma wash_push (g : f.Monic) (g' : f'.Monic)
    (s : w.scale = v.scale) (a) : v (f.push a) = f'.push (w a) := by
  by_contra ne
  have := rk_strictMono (lt_of_le_of_ne (h a) (Ne.symm ne))
  rw [push_monic g', v.rk_apply, w.rk_apply, s, push_monic g] at this
  exact this.false

lemma wash_pull (g : f.Epic) (g' : f'.Epic)
    (s : w.scale = v.scale) (a) : w (f.pull a) = f'.pull (v a) := by
  by_contra ne
  have := rk_strictMono (lt_of_le_of_ne (h.pull a) ne)
  rw [pull_epic g',← w.map_top,← v.map_top, w.rk_apply,w.rk_apply,v.rk_apply,v.rk_apply,
    pull_epic g,s,mul_add,mul_sub] at this
  exact this.false

end Wash.Follows


namespace Coat

private lemma both {C : Ac} [Abel C] {X Y : C}
    {f : Mor X Y} {g} (p : f ≫ₐ g = aid X) :
    f.Monic ∧ g.Epic :=
  have h : Function.LeftInverse g f := fun x => by
    rw [← Mor.seq_apply,p]; simp
  ⟨h.injective,h.surjective⟩

variable {b : Bench} {H : Heart}
variable {G : Type} [AddCommGroup G] {R : Graded b.N G} {c : Coat R}
variable {d : c.Ink b.A}

private lemma split (a : d.Adder) {X Y} (f : b.Arr X Y) (h : d.ok f) :
    ∃ (Z : b.N) (i : b.Arr X Z) (r : b.Arr Z X) (p : b.Arr Z Y) (s : b.Arr Y Z),
      d.ok i ∧ d.ok r ∧ d.ok p ∧ d.ok s ∧ i ≫ₐ r = aid _ ∧ s ≫ₐ p = aid _ ∧ i ≫ₐ p = f := by
  let J := Fidx.sum .one .one
  let x : J := Sum.inl ()
  let y : J := Sum.inr ()
  have xy : x ≠ y := Sum.inl_ne_inr
  let A : J → b.N := Sum.elim (fun _ => X) (fun _ => Y)
  let t := b.F.mapBipro (a.sum J A)
  let g : b.Arr (A x) (A y) := f
  refine ⟨(a.sum J A).obj, t.incl x + (g ≫ₐ t.incl y), t.proj x, t.proj y, t.incl y,
    d.add (a.incl J A x) (d.seq (show d.ok g from h) (a.incl J A y)), a.proj J A x,
    a.proj J A y, a.incl J A y, ?_, t.diag y, ?_⟩
  · change (t.incl x + (g ≫ₐ t.incl y)) ≫ₐ t.proj x = aid _
    rw [Mor.add_seq,Mor.seq_assoc,t.off (Ne.symm xy),t.diag,Mor.seq_zero,add_zero]
  · change (t.incl x + (g ≫ₐ t.incl y)) ≫ₐ t.proj y = g
    rw [Mor.add_seq,Mor.seq_assoc,t.off xy,t.diag,Mor.seq_aid,zero_add]

variable {e : b.Eye H}

lemma Score.squint (a : d.Adder) (x : Score e d) :
    ∃ (Z : b.N) (P Q : Sb (e.eval Z)), ∀ {D} (v : Film e d.toMedium D),
      (∀ X Y, (v.wash X).scale = (v.wash Y).scale) →
      x.weight v = gap (v.wash _ P) (v.wash _ Q) := by
  obtain ⟨Z,i,r,p,s,hi,hr,hp,hs,ir,sp,ip⟩ := split a _ x.ok
  refine ⟨_, (e.map i).push x.src, (e.map p).pull x.tgt, ?_⟩
  intro D v sl
  have j := (v.follows hi).wash_push
    (both (g := e.map r) (by rw [← e.map_seq, ir,e.map_aid])).1
    (both (g := v.sp r) (by rw [← v.seq hi hr, ir,v.id])).1 (sl ..) x.src
  have k := (v.follows hp).wash_pull
    (both (f := e.map s) (by rw [← e.map_seq, sp,e.map_aid])).2
    (both (f := v.sp s) (by rw [← v.seq hs hp, sp,v.id])).2 (sl ..) x.tgt
  rw [j,k,weight,← ip,v.seq hi hp,Mor.seq_push,Mor.gap_gc]

end Coat
end OAI.NumberTheory.Langlands.LatticeModifications
