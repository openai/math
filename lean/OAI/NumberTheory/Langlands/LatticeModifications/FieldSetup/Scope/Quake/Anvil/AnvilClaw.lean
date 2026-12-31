module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Sides
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Actual
import OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth.Complete

/-!
# Claws

Accuracy on an edge transfers to the other side. In a crossing, need
accuracy also on its partner edge (on either side), and incur a toll.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {r : S.Reading}

open Exchange

abbrev sides (q : l.Quake) : Sides S.n S.Emb S.Leg :=
  ⟨S.aux, q.shape.order, q.shape.step, q.shape.rank_one, q.shape.nodup, q.shape.mem, l.perm⟩

variable {x y : q.Pair} {i j : S.Leg} {s t : Bool} {c d : ℝ}

lemma paid (h : q.Toll c) (s t : Bool) : (sides q).Paid q.tag s t c :=
  Sides.Paid.sides (show (sides q).Paid q.tag false true c from h) s t

lemma sync (x : q.Pair) (s t : Bool) :
    Sides.Matches (S := sides q) (f := q.tag) (s := s) (t := t) (x.string s) (x.string t) := by
  cases s <;> cases t
  · exact .refl _
  · exact x.compat
  · exact .symm x.compat
  · exact .refl _

abbrev here (x : q.Pair) (s) := (x.string s).lat
abbrev prev (x : q.Pair) (s) (i) := here x s (src (q.arr s) i)
abbrev nextLat (x : q.Pair) (s) (i) := here x s (dst (q.arr s) i)

lemma walk (x : q.Pair) (s i) :
    (q.shape.step i).Modifies (q.tag (.inl i)).z (prev x s i) (nextLat x s i) :=
  Sides.travel (S := sides q) (f := q.tag) (s := s) (x.string s) i

abbrev Flip (q : l.Quake) (s t) := Exchange.Flip (q.arr s) (q.arr t)
abbrev Partner (q : l.Quake) (s t i j) := Flip q s t i j ∨ Flip q s t j i

lemma flip_ne (h : Flip q s t i j) : s ≠ t := by
  rintro rfl; exact h.no_plain rfl


lemma bool_or (hne : s ≠ t) (u) : u = s ∨ u = t := by
  cases s <;> cases t <;> cases u <;> simp_all

lemma cut_split (hc : q.Toll c) (s t i) :
    (Meets (q.arr s) (q.arr t) (src (q.arr s) i) (src (q.arr t) i) ∧
      Meets (q.arr s) (q.arr t) (dst (q.arr s) i) (dst (q.arr t) i)) ∨
    ∃ j, Partner q s t i j ∧
      ∃ w, Separates (q.tag (.inl i)) (q.tag (.inl j)) w ∧ -Real.log ‖w‖ ≤ c := by
  rcases (paid hc s t).2 with e|⟨a,b,e,w,sep,le⟩
  · exact .inl ⟨e.inbound i, e.outbound i⟩
  by_cases ha : i = a
  · subst i; exact .inr ⟨b,.inl e,w,sep,le⟩
  by_cases hb : i = b
  · subst i; exact .inr ⟨a,.inr e,w,sep.symm,le⟩
  exact .inl ⟨e.inbound ha hb, e.outbound ha hb⟩

lemma flip_first (h : Flip q s t i j) (x : q.Pair) :
    prev x s i = prev x t j := (sync x s t).2 _ _ h.first

lemma flip_middle (h : Flip q s t i j) (x : q.Pair) :
    nextLat x s i = prev x s j := congrArg (here x s) h.middle

lemma flip_last (h : Flip q s t i j) (x : q.Pair) :
    nextLat x s j = nextLat x t i := (sync x s t).2 _ _ h.last


lemma connectors (h : Partner q s t i j) :
    ∃ a : Step S.n S.Emb, ∀ x : q.Pair,
      a.Modifies (q.tag (.inl j)).z (prev x s i) (prev x t i) ∧
      a.Modifies (q.tag (.inl j)).z (nextLat x s i) (nextLat x t i) := by
  have core {s t} (e : Flip q s t i j) (x : q.Pair) :
      (q.shape.step j).Modifies (q.tag (.inl j)).z (prev x s i) (prev x t i) ∧
      (q.shape.step j).Modifies (q.tag (.inl j)).z (nextLat x s i) (nextLat x t i) := by
    rw [flip_first e, ← flip_middle e.symm, flip_middle e, ← flip_last e]
    exact ⟨walk .., walk ..⟩
  rcases h with e|e
  · exact ⟨_, core e⟩
  · exact ⟨_, fun x => ⟨reverse (core e.symm x).1, reverse (core e.symm x).2⟩⟩

def Claw (x y : q.Pair) (s i) (d : ℝ) :=
  Coset.Close (D p d) (prev x s i) (prev y s i) ∧
  Coset.Close (D p d) (nextLat x s i) (nextLat y s i)

lemma Claw.mono (h : Claw x y s i d) {e} (le : e ≤ d) :
    Claw x y s i e := ⟨h.1.mono (Danti le), h.2.mono (Danti le)⟩


lemma Claw.pass (hc : q.Toll c)
    (h : Claw x y t i (d+c))
    (hj : ∀ j, Partner q s t i j → ∃ u, Claw x y u j (d+c)) :
    Claw x y s i d := by
  rcases le_or_gt d 0 with hd|hd
  · exact ⟨Sides.close_flat hd .., Sides.close_flat hd ..⟩
  have le := le_add_of_nonneg_right (a := d) hc.1
  rcases cut_split hc s t i with ⟨ep,en⟩ | ⟨j,e,w,sep,b⟩
  · unfold Claw prev nextLat here
    rw [(sync x s t).2 _ _ ep, (sync x s t).2 _ _ en,
        (sync y s t).2 _ _ ep, (sync y s t).2 _ _ en]
    exact h.mono le
  obtain ⟨u,hu⟩ := hj j e
  have one : Coset.Close (D p (d+c)) (prev x s i) (prev y s i) ∨
      Coset.Close (D p (d+c)) (nextLat x s i) (nextLat y s i) := by
    rcases e with e|e <;> rcases bool_or (flip_ne e) u with rfl|rfl
    · right; rw [flip_middle e, flip_middle e]; exact hu.1
    · left; rw [flip_first e, flip_first e]; exact hu.1
    · left; rw [← flip_middle e, ← flip_middle e]; exact hu.2
    · right; rw [flip_last e, flip_last e]; exact hu.2
  obtain ⟨a,m⟩ := connectors e
  have cost : -Real.log ‖w‖ < d+c := by linarith
  have le' : d ≤ d+c - -Real.log ‖w‖ := by linarith

  rcases one with ha|ha
  · refine ⟨ha.mono (Danti le), ?_⟩
    exact (actualKit.corner sep (reverse (walk ..)) (m x).2
      (reverse (walk ..)) (m y).2 cost ha h.2).mono (Danti le')
  · refine ⟨?_, ha.mono (Danti le)⟩
    exact (actualKit.corner sep (walk ..) (m x).1
      (walk ..) (m y).1 cost ha h.1).mono (Danti le')

/-! Frobenius at the empty prefix -/

lemma coset_limit {n} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {I : ℝ → Ideal R}
    (hc : CompleteDepth I)
    (hb : CompleteDepth (fun s => (I s).comap (algebraMap A R)))
    {f : ℕ → ℝ} (mono : Monotone f) (pos : 0 < f 0) (top : ∀ b, ∃ k, b ≤ f k)
    {x y : Coset n E A R} (h : ∀ k, Coset.Close (I (f k)) x y) :
    x = y := by
  obtain ⟨x,rfl⟩ := Coset.mk_surjective x
  obtain ⟨y,rfl⟩ := Coset.mk_surjective y
  choose a ha using fun k => Coset.close_mk.mp (h k)
  obtain ⟨b, he⟩ := hb.complete_gauge f mono pos top a (fun k => by
    have ht := ((ha (k+1)).mono (hc.anti (mono (Nat.le_succ k)))).trans (ha k).symm
    rw [Gauge.Congr, map_mul, map_mul, mul_right_inj] at ht
    exact (Gauge.congr_map _).mp ht)
  refine Coset.mk_eq_mk.mpr ⟨b, hc.sep_gauge (fun s _ => ?_)⟩
  obtain ⟨k,le⟩ := top s
  exact ((Gauge.Congr.mul (.refl ..) ((Gauge.congr_map _).mpr (he k))).trans
    (ha k)).mono (hc.anti le)

lemma vertex_cases (v : (q.profile s).Vertex) :
    v = 0 ∨ ∃ i, v = dst (q.arr s) i := by
  refine (Fin.eq_zero_or_eq_succ v).imp_right ?_
  rintro ⟨j,rfl⟩
  obtain ⟨i,rfl⟩ := (q.arr s).legEquiv.symm.surjective j
  exact ⟨i,rfl⟩

lemma wrap (hd : 0 < d)
    (h : Coset.Close (D p d) (here x s (Fin.last _)) (here y s (Fin.last _))) :
    Coset.Close (D p (p*d)) (here x s 0) (here y s 0) := by
  unfold here
  rw [(x.string s).start, (y.string s).start]
  exact h.shiftMap _ _ _ _ ((boxOK q s).fw hd)

def Static (x y : q.Pair) : Prop :=
  IsEmpty S.Leg → ∀ s, here x s 0 = here y s 0

lemma static_of_close (hd : 0 < d)
    (h : Coset.Close (D p d) (here x s 0) (here y s 0)) :
    Static x y := by
  intro hem t
  unfold here
  rw [(sync x t s).2 _ _ meets_zero, (sync y t s).2 _ _ meets_zero]
  have e : Fin.last _ = (0 : (q.profile s).Vertex) :=
    (vertex_cases _).resolve_right (by rintro ⟨i,_⟩; exact hem.false i)
  refine coset_limit (boxOK q s).toCompleteDepth (boxOK q s).base
    (f := fun k => (p : ℝ)^k*d) (fun _ _ le => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ pgt.le le) hd.le) (by simpa)
    (fun b => ?_) (fun k => ?_)
  · obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (b/d) (@pgt p)
    exact ⟨k,(div_le_iff₀ hd).mp hk.le⟩
  · induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact wrap (mul_pos (pow_pos (zero_lt_one.trans pgt) _) hd) (by rw [e]; exact ih)


lemma last_or_static (h : Static x y) (s) :
    here x s 0 = here y s 0 ∨ ∃ i, Fin.last _ = dst (q.arr s) i := by
  refine (vertex_cases _).imp_left fun e => h ⟨fun i => ?_⟩ s
  have hv := (pos (q.arr s) i).isLt
  have hz := congrArg Fin.val e
  simp only [Fin.val_last, Fin.val_zero] at hz
  omega

def Aux (x y : q.Pair) (k : S.clock.Aux) (d : ℝ) :=
  Coset.Close (D p d) ((x.string false).aux k) ((y.string false).aux k)

lemma aux_iff (s) {k} : Aux x y k d ↔
    Coset.Close (D p d) ((x.string s).aux k) ((y.string s).aux k) := by
  rw [(sync x s false).1 k, (sync y s false).1 k]
  rfl

abbrev depart {q : l.Quake} {s : Bool} (g : (q.profile s).BoxIdx → ℝ) (i : S.Leg) :=
  g (.inl (dst (q.arr s) i))

lemma box_iff {g} (hg : (q.profile s).Native p g) :
    Tags.String.Box (D p) g (x.string s) (y.string s) ↔
      Static x y ∧ (∀ i, Claw x y s i (depart g i)) ∧ (∀ k, Aux x y k (g (.inr k))) := by
  simp_rw [aux_iff s]
  constructor
  · exact fun h => ⟨static_of_close (hg.pos _) (h.lat 0),
      fun i => ⟨(h.lat _).mono (Danti (hg.leg _)), h.lat _⟩, h.aux⟩

  · rintro ⟨hst,h,ha⟩
    refine ⟨fun v => ?_, ha⟩
    rcases vertex_cases v with rfl|⟨i,rfl⟩
    · change Coset.Close _ (here x s _) _
      rcases last_or_static hst s with e|⟨i,e⟩
      · rw [e]; rfl
      exact (wrap (hg.pos _) (by rw [e]; exact (h i).2)).mono (Danti hg.cut)
    · exact (h i).2
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil
