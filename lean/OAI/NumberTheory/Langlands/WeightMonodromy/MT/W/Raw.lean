module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Respond

/-!
# Shifted-list windows

The semantic realization is simply a sum of reading groups
multiplied by money (powers of p, in Teichmuller brackets). Using
the query-response invariant we have strictness: the grades are
ordinary windows with precisely the predicted profiles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter
open scoped Classical

structure Row where
  k : ℕ
  f : Image
  beam : Beam f

/-- A list with at least one *unshifted* row. -/
@[ext] structure Sheetlet where
  rows : Finset Row
  root : ∃ r ∈ rows, r.k = 0

def lone {f} (h : Beam f) : Sheetlet :=
  ⟨{⟨0,f,h⟩},_,Finset.mem_singleton_self _,rfl⟩

namespace Sheetlet

lemma ne (s : Sheetlet) : s.rows.Nonempty := let ⟨_,h,_⟩ := s.root; ⟨_,h⟩

def low (s : Sheetlet) {α : Type*} [SemilatticeInf α] (f : Row → α) :=
  s.rows.inf' s.ne f

def add (s : Sheetlet) (r : Row) : Sheetlet :=
  ⟨insert r s.rows, let ⟨_,h,e⟩ := s.root; ⟨_,Finset.mem_insert_of_mem h,e⟩⟩

private lemma induction (P : Sheetlet → Prop)
    (base : ∀ {f} (h : Beam f), P (lone h))
    (step : ∀ (s : Sheetlet) (r : Row), (∀ a ∈ s.rows, a.k ≤ r.k) → P s → P (s.add r))
    (s : Sheetlet) : P s := by
  induction eq : s.rows.card using Nat.strongRecOn generalizing s with
  | ind n ih =>
    obtain ⟨r,m,z⟩ := s.root
    by_cases h : (s.rows.erase r).Nonempty
    · obtain ⟨t,a,k⟩ := Finset.exists_max_image _ Row.k h
      obtain ⟨ne,mt⟩ := Finset.mem_erase.mp a
      let u : Sheetlet := ⟨s.rows.erase t,r,Finset.mem_erase.mpr ⟨ne.symm,m⟩,z⟩
      have hu : u.rows.card < n := eq ▸ Finset.card_erase_lt_of_mem mt
      rw [show s = u.add t from Sheetlet.ext (Finset.insert_erase mt).symm]
      refine step u t ?_ (ih _ hu u rfl)
      intro b hb
      by_cases e : b = r
      · rw [e,z]; exact Nat.zero_le _
      exact k b (Finset.mem_erase.mpr ⟨e,(Finset.mem_erase.mp hb).2⟩)
    · rcases r with ⟨i,f,b⟩
      change i = 0 at z
      subst i
      have e := Finset.insert_erase m
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at e
      rw [show s = lone b from Sheetlet.ext e.symm]
      exact base b

end Sheetlet

def jaw (p : ℕ) (s : Sheetlet) : Image :=
  s.low fun r => (r.f ⊔ 0) + rate (fee p r.k)

lemma jaw_lone (p) {f} (h : Beam f) : jaw p (lone h) = f ⊔ 0 := by
  simp [jaw,Sheetlet.low,lone,fee,rate_zero]

lemma jaw_add (p) (s : Sheetlet) (r) :
    jaw p (s.add r) = jaw p s ⊓ ((r.f ⊔ 0) + rate (fee p r.k)) := by
  unfold jaw Sheetlet.low
  simp only [Sheetlet.add]
  rw [Finset.inf'_insert s.ne, inf_comm]

namespace Hub

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {l : ℕ}

structure Uses (H : Hub B p) (A : Node p) (R : ℝ) (s : Sheetlet) : Prop where
  valid (r) : r ∈ s.rows → H.Valid A R r.f

def share (H : Hub B p) (A : Node p) (l : ℕ) (R : ℝ) (m : Model B) (r : Row) :=
  (hear m (H.query A l R r.f)).map (piHom (biller A l r.k))

structure Built (H : Hub B p) (A : Node p) (R : ℝ) (s : Sheetlet) (P : Plate B A l) : Prop where
  sheet : Sheet H A (film p R (jaw p s)) P
  heard (m) : hear m P = s.rows.sup (H.share A l R m)
  band (i : Fin l) : InRange A R (film p R (jaw p s) i)
  resp (k) : (∀ r ∈ s.rows, r.k ≤ k) → H.Responds A R P k

def raw (H : Hub B p) (A : Node p) (l : ℕ) (R : ℝ) (s : Sheetlet) : Plate B A l :=
  Classical.epsilon (Built H A R s)

variable {A : Node p} {H : Hub B p} {R : ℝ} {s : Sheetlet}

lemma share_lone (m : Model B) {f} (h : Beam f) :
    (lone h).rows.sup (H.share A l R m) = hear m (H.query A l R f) := by
  have w : piHom (biller A l 0) = AddMonoidHom.id _ :=
    AddMonoidHom.ext fun x => funext fun j => by
      change Stack.teich p l _ * x j = x j
      rw [pow_zero,map_one,one_mul]
  simp [lone,share,w]

lemma Uses.built (u : Uses H A R s) (l : ℕ) : Built H A R s (H.raw A l R s) := by
  suffices ∃ P : Plate B A l, Built H A R s P from Classical.epsilon_spec this
  induction s using Sheetlet.induction with
  | @base f h =>
    have v : H.Valid A R f := u.valid _ (Finset.mem_singleton_self _)
    have e : (film p R (jaw p (lone h)) : Fin l → _) = film p R f :=
      funext fun i => by rw [jaw_lone]; exact lit_pos ..
    refine ⟨H.query A l R f,e.symm ▸ v.sheet _,?_,e.symm ▸ (fun i => v.range i),
      fun k _ => v.respond l k⟩
    intro m
    exact (share_lone ..).symm
  | step s r k ih =>
    obtain ⟨P,h⟩ := ih ⟨fun _ a => u.valid _ (Finset.mem_insert_of_mem a)⟩
    have v := u.valid r (Finset.mem_insert_self ..)
    have a := h.resp _ k
    obtain ⟨p,b⟩ := a.step h.sheet h.band v
    refine ⟨_,by rwa [jaw_add],?_,by rwa [jaw_add],?_⟩
    · intro m
      rw [hear_listen,h.heard,Sheetlet.add]
      simp only [Finset.sup_insert]
      exact sup_comm ..
    · intro t kt
      exact a.next h.sheet h.band v (kt r (Finset.mem_insert_self ..))
        (h.resp t fun _ i => kt _ (Finset.mem_insert_of_mem i))

variable {m : Model B}

lemma Uses.speak (u : Uses H A R s) {r} (hr : r ∈ s.rows)
    {x} (hx : m.Read (H.query A l R r.f) x) :
    m.Read (H.raw A l R s) (fun j => biller A l r.k (x j)) := by
  have e := (Finset.le_sup (f := H.share A l R m) hr).trans ((u.built l).heard m).ge
  exact e (x := piHom (biller A l r.k) x) ⟨x,hx,rfl⟩

lemma Uses.reason (u : Uses H A R s) {x} (hx : m.Read (H.raw A l R s) x)
    (P : (Ω → Stack p l A.s) → Prop)
    (one : ∀ r ∈ s.rows, ∀ y, m.Read (H.query A l R r.f) y →
      P (fun j => biller A l r.k (y j)))
    (add : ∀ a b, P a → P b → P (a+b)) : P x := by
  have a : x ∈ ⨆ r : s.rows, H.share A l R m r :=
    ((u.built l).heard m |>.le.trans
      (Finset.sup_le fun r k => le_iSup (fun z : s.rows => H.share A l R m z) ⟨r,k⟩)) hx
  obtain ⟨r,hr⟩ := s.ne
  refine AddSubgroup.iSup_induction (C := P) _ a ?_ ?_ add
  · rintro ⟨_,t⟩ _ ⟨_,b,rfl⟩
    exact one _ t _ b
  · simpa using! one r hr _ (m.read_const _ 0)

/-- Transfer across nodes commutes with billing. -/
lemma rel_bill {D} (e : Edge A D) {x y} (h : e.SRel (l := l) x y) (k) :
    e.SRel (biller A l k x) (biller D l k y) := by
  apply Edge.SRel.mul _ h
  rw [Edge.stack_iff]
  simp

lemma Uses.rises {D} (u : Uses H A R s) (v : Uses H D R s) (e : Edge A D) :
    Rises e (H.raw A l R s) (H.raw D l R s) := by
  intro m x y hx hy t
  have a : ∃ z, m.Read (H.raw D l R s) z ∧ ∀ j, e.SRel (x j) (z j) := by
    refine u.reason hx (fun x => ∃ z, m.Read (H.raw D l R s) z ∧ ∀ j, e.SRel (x j) (z j)) ?_ ?_
    · intro r k _ b
      obtain ⟨_,sz,h⟩ := Safe.lift (b.mono ((u.valid r k).sheet _).floor) e
      exact ⟨_,v.speak k ((u.valid r k).rises (v.valid r k) e m b sz h),
        fun j => rel_bill e (h j) r.k⟩
    · rintro _ _ ⟨_,a,h⟩ ⟨_,b,k⟩
      exact ⟨_,a.add b,fun j => (h j).add (k j)⟩
  obtain ⟨z,b,h⟩ := a
  obtain ⟨r,k,r0⟩ := s.root
  have sz := b.mono (v.built l).sheet.floor
  have hz := ((u.valid r k).rises (v.valid r k) e).kills m
    (hy.sub sz) (fun j => by simpa using (t j).sub (h j))
  have w := (v.speak k hz).add b
  rw [r0] at w
  simpa [biller,times] using w

lemma Uses.lone {f} {b : Beam f} (u : Uses H A R (lone b)) :
    H.raw A l R (lone b) = H.query A l R f := by
  apply eq_by
  intro m x
  change x ∈ hear m (H.raw A l R _) ↔ x ∈ hear m (H.query A l R _)
  rw [(u.built l).heard,share_lone]

variable (H)

lemma ev_uses (hr : 0 < R) (s : Sheetlet) :
    ∀ᶠ A in big p, Uses H A R s := by
  have t := (eventually_all_finite s.rows.finite_toSet).mpr
    (fun r _ => H.ev_valid hr r.beam)
  exact t.mono fun _ a => ⟨a⟩

lemma raw_signal (l) (hr : 0 < R) (s : Sheetlet) :
    Signal H (film p R (jaw p s)) (fun A => H.raw A l R s) :=
  ⟨(H.ev_uses hr s).mono fun _ u => (u.built l).sheet, (H.ev_uses hr s).mono fun _ u =>
    (H.ev_uses hr s).mono fun _ v => u.rises v⟩

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
