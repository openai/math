module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Replenish
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore

/-!
# Horizontal law at one marker, from protection of glide steps

Connect the given sacks by a track at the common marker; all nodes
can be lifted to sacks at that marker, and the tape steps handle
arbitrary payloads by applying the protection hypothesis after
whiskering.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Tow

variable {I : Type}

def GlideLaw (s : Station I) (M : Machine I) :=
  ∀ {p : Lamps M}, Aboard s p →
    ∀ ⦃a b x y z m c⦄, Moment s a x y m c → Moment s b x z m c →
      s.F.White x → Abuts s.U y z → (∀ᶠ i in s.U.f, y i ≤ z i) →
      ∀ ⦃f : Tape M a b⦄, f.Glides s.U →
        f.Neutral s p ∧ ∀ P : Plate p, Squeeze s x x P P → f.Fills s P P

/-- ABI premise for downstream. -/
class TowKit : Prop where
  glide {I : Type} (s : Station I) (M : Machine I) : GlideLaw s M
  replenishes {I : Type} {s : Station I} : s.Adjusted → Replenishes s

variable {s : Station I} {M : Machine I}

theorem Tape.Glides.wr {a b d : Batch M.N} {f : Tape M a b} {U}
    (h : f.Glides U) (t : d.Clean U) (u : Fresh U a d) (v : Fresh U b d) :
    (f.wr d).Glides U := by
  filter_upwards [h,t,u,v] with i h t u v
    using pierKit.wr _ h t (Finset.disjoint_union_left.mpr ⟨u,v⟩).symm

namespace Sack

variable {x : Qty} {Y : I → Tokens} {m : I → Marker}
  {r : Region M} {c : ℝ} {A B : Sack M}
  (law : GlideLaw s M)
  (v : Allowed s.U s.K s.F Y) (sp : RoleSpare s.U Y)
  (bef : ∀ᶠ i in s.U.f, (s.K i).Before (Y i) (m i).word)

theorem fit_mono (a : Avoids s A.box Y) (ha : A.Mono s m)
    (b : ∀ᶠ i in s.U.f, (s.K i).Before (Y i) (m i).word) :
    A.Fit s Y :=
  (a.and (ha.and b)).mono fun _ ⟨p,q,r⟩ => ⟨p,fun j => (q j).symm ▸ r⟩

include law v sp bef

theorem lulls_moments
    (p : Moment s A.box x A.year m c) (q : Moment s B.box x B.year m c)
    (a : Avoids s A.box Y) (b : Avoids s B.box Y)
    (g : Abuts s.U A.year B.year) (le : ∀ᶠ i in s.U.f, A.year i ≤ B.year i)
    {f : Tape M A.box B.box} (u : f.Uses s.U r) (h : f.Glides s.U) :
    Lulls s x Y r A B f where
  uses := u
  fees := le
  keeps hp _ d l white := by
    obtain ⟨w,t,fr⟩ := l.freight v sp
    have fa : (uniform A.box A.year m).Fit s d.use :=
      (fit_mono (A := uniform A.box A.year m) a uniform_mono bef).mono l.reserve
    have fb : (uniform B.box B.year m).Fit s d.use :=
      (fit_mono (A := uniform B.box B.year m) b uniform_mono bef).mono l.reserve
    exact law hp (p.wr fr fa (p.near.plus_approach t)) (q.wr fr fb (q.near.plus_approach t))
      white (g.wr _) (le.mono fun _ e c => add_le_add_left (e c) _) (h.wr fr.clean fa.fresh fb.fresh)

omit law v sp bef

/-- Steps restricted to mono glide steps. -/
inductive Latch (s : Station I) (x : Qty) (c : ℝ) (m : I → Marker)
    (Y : I → Tokens) (r : Region M) (P : Sack M → Prop) : Sack M → Sack M → Prop where
| step {a b : Sack M} (f : Tape M a.box b.box) :
    a.Valid s x c → a.Fit s Y → P a →
    b.Valid s x c → b.Fit s Y → P b →
    Moment s a.box x a.year m c → Moment s b.box x b.year m c →
    Abuts s.U a.year b.year → (∀ᶠ i in s.U.f, a.year i ≤ b.year i) →
    f.Uses s.U r → f.Glides s.U → Latch s x c m Y r P a b
| symm {a b} :
    Latch s x c m Y r P a b → Latch s x c m Y r P b a
| trans {a b d} :
    Latch s x c m Y r P a b → Latch s x c m Y r P b d → Latch s x c m Y r P a d

include bef in
private theorem byTrack (P : Sack M → Prop) (Q : Batch M.N → (I → Qty) → Prop)
    (node : ∀ a y, Q a y → Moment s a x y m c ∧ Avoids s a Y ∧
      Approaches s.U s.F y x ∧
      ∀ k, (mk a y k).Mono s m → P (mk a y k))
    {a b y z} (t : Track s.U r Q a y b z) :
    ∀ k l, (mk a y k).Mono s m → (mk b z l).Mono s m →
      Latch s x c m Y r P (mk a y k) (mk b z l) := by
  induction t with
  | symm _ ih => exact fun k l mk ml => .symm (ih l k ml mk)
  | trans _ _ ih ij =>
    exact fun k l mk ml => .trans (ih k _ mk uniform_mono) (ij _ l uniform_mono ml)
  | @step a y b z f p q le u gl =>
    intro k l mk ml
    obtain ⟨ma,aa,ta,pa⟩ := node a y p
    obtain ⟨mb,ab,tb,pb⟩ := node b z q
    refine .step f ((sails_moment mk ma).valid ta) (fit_mono aa mk bef) (pa _ mk)
      ((sails_moment ml mb).valid tb) (fit_mono ab ml bef) (pb _ ml)
      ma mb ?_ le u gl
    simpa [Abuts] using tb.tendsto.sub ta.tendsto

include sp

theorem latch_mono (supply : Replenishes s)
    (wealth : ∀ᶠ i in s.U.f, Spigot.Supply (M.bench i).rank)
    (pad : 0 ≤ s.pad) (hr : BankZone s.U r)
    (p : A.Valid s x c) (q : B.Valid s x c)
    (a : A.FitsMono s Y m) (b : B.FitsMono s Y m) :
    Latch s x c m Y r (fun z => z.Mono s m ∧
      (High s m → A.Serene s → B.Serene s → z.Serene s)) A B := by
  have ok := a.ok.mono fun _ k => And.intro k.1 k.2.1
  have g : Abuts s.U A.year B.year := by
    simpa [Abuts] using q.approaches.tendsto.sub p.approaches.tendsto
  have t := supply.tow wealth hr ((p.sailed pad).moment a.mono ok)
    ((q.sailed pad).moment b.mono ok) g sp
    (Eventually.mono a.fit fun _ h => h.1) (Eventually.mono b.fit fun _ h => h.1)
  refine byTrack (a.ok.mono fun _ k => k.2.2) _ _ ?_ t _ _ a.mono b.mono
  rintro d w ⟨h,g,k,l⟩
  exact ⟨h,k,⟨h.near.supports,h.near.current,h.near.le,
    by simpa using Tendsto.add g p.approaches.tendsto⟩,
    fun _ mono => ⟨mono,fun _ j z => l ⟨j,z⟩⟩⟩

include law v

theorem windlass_mono (supply : Replenishes s)
    (wealth : ∀ᶠ i in s.U.f, Spigot.Supply (M.bench i).rank)
    (pad : 0 ≤ s.pad) (hr : BankZone s.U r)
    (p : A.Valid s x c) (q : B.Valid s x c)
    (a : A.FitsMono s Y m) (b : B.FitsMono s Y m) :
    Windlass s x c Y r (fun z => z.Mono s m ∧
      (High s m → A.Serene s → B.Serene s → z.Serene s)) A B := by
  have lift (P : Sack M → Prop) {a b} (bef : s.Before Y (fun i => (m i).word))
      (t : Latch s x c m Y r P a b) : Windlass s x c Y r P a b := by
    induction t with
    | symm _ ih => exact .symm ih
    | trans _ _ ih ij => exact .trans ih ij
    | step f a k l b t n h g z e u w =>
      exact .step f a k l b t n (lulls_moments law v sp bef h g
        (Eventually.mono k (fun _ => And.left))
        (Eventually.mono t (fun _ => And.left)) z e u w)
  exact lift _ (a.ok.mono fun _ k => k.2.2) (latch_mono sp supply wealth pad hr p q a b)

end Sack

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
