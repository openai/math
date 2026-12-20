module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Sail
public import OAI.NumberTheory.RankCircuits.LT.Base.Fixed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

variable {K : Type} [Field K] [NumberField K]

@[ext]
structure Token (t : Flight F E) where
  p : Reed F
  irreducible : ∀ x, x^2 ≠ t.i p.a + t.i p.b * x

structure Side (t : Flight F E) (K : Type) [Field K] [NumberField K] where
  i : F →+* K
  j : K →+* E
  σ : K →+* K
  n : ℕ
  k : ℕ
  base : ∀ x, j (i x) = t.i x
  kn : k * n = t.d
  sail : Sail i σ n
  sailB : ∀ r, Sail (B.map r i) (B.map r σ) n

namespace Side

variable (t : Flight F E)

theorem free : ∃ u : E, ∀ j, 0 < j → j < t.d → IsUnit (u - t.job^[j] u) := by
  have : ∃ u, t.σ u ≠ u := by
    by_contra! h
    have e : t.σ = 1 := RingEquiv.ext h
    exact t.prime.ne_one (by rw [← t.order,e,orderOf_one])
  obtain ⟨u,h⟩ := this
  have pt : Function.IsPeriodicPt t.job t.d u := t.job_d u
  rcases (Nat.dvd_prime t.prime).mp pt.minimalPeriod_dvd with p|p
  · exact (h (by simpa only [p, Function.iterate_one] using! Function.iterate_minimalPeriod (f := t.job) (x := u))).elim
  refine ⟨u,fun j pos lt => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun e => ?_)⟩
  have dj := (show Function.IsPeriodicPt t.job j u from e.symm).minimalPeriod_dvd
  exact lt.not_ge (Nat.le_of_dvd pos (p ▸ dj))

theorem prismB (K : Type) [Field K] [NumberField K] (r : Row) : Prism (B K r) :=
  ⟨Air r,XL.Seed.Emb K,inferInstance,inferInstance,inferInstance,B.eval r,fun x => (B.unit_iff x).mpr⟩

def up : Side t E where
  i := t.i
  j := RingHom.id _
  σ := t.job
  n := t.d
  k := 1
  base _ := rfl
  kn := one_mul _
  sail := ⟨t.i.injective,t.fixed,t.job_d,free t,t.prime.pos,.of_field _⟩
  sailB r := ⟨(B.map_isometry _ _).injective,t.fixedB,t.jobB_d,by
    obtain ⟨u,h⟩ := free t
    refine ⟨B.diag r u,fun j hj hd => ?_⟩
    rw [← t.deckB,B.map_diag,t.deck_iterate,← map_sub]
    exact (h j hj hd).map _,t.prime.pos,prismB _ _⟩

theorem sail_id {R : Type} [CommRing R] (r : Prism R) :
    Sail (RingHom.id R) (RingHom.id R) 1 :=
  ⟨Function.injective_id, by simp, fun _ => rfl, ⟨0, fun j hj h => by omega⟩, Nat.one_pos,r⟩

theorem block_id (r : Row) : B.map r (RingHom.id K) = RingHom.id _ := by
  ext x a; simp; congr 1

def down : Side t F where
  i := RingHom.id _
  j := t.i
  σ := RingHom.id _
  n := 1
  k := t.d
  base _ := rfl
  kn := mul_one _
  sail := sail_id (.of_field _)
  sailB r := by rw [block_id]; exact sail_id (prismB _ _)

end Side

variable {t : Flight F E}

def Token.loc (q : Token t) (r : Row) : Reed (B F r) := q.p.map (B.diag r)

namespace Side

variable (s : Side t K)

theorem kpos : 0 < s.k := Nat.pos_of_ne_zero fun h => t.prime.ne_zero (by rw [← s.kn,h,zero_mul])

def Solves (q : Token t) (δ : GL2 K) : Prop :=
  bfold (GL2.map s.σ) s.n δ = GL2.map s.i q.p.mat

def Tagged (q : Token t) (δ : GL2 K) : Prop :=
  traceDet (bfold (GL2.map s.σ) s.n δ) = traceDet (GL2.map s.i q.p.mat)

theorem tagged_fiber {q δ} (h : s.Solves q δ) (x) :
    s.Tagged q x ↔ ∃ g, whirl s.σ δ g = x := s.sail.fiber h x

theorem tagged_solves {q δ} (h : s.Tagged q δ) : ∃ y, s.Solves q y := by
  obtain ⟨_,hy⟩ := s.sail.center q.p h
  exact ⟨_,hy⟩

theorem tagged_whirl (q δ x) : s.Tagged q (whirl s.σ δ x) ↔ s.Tagged q δ := by
  simp only [Tagged, whirl, bfold_traceDet_action s.σ s.sail.period]

theorem tagged_unique {q q' δ} (h : s.Tagged q δ) (h' : s.Tagged q' δ) : q = q' := by
  have e := h.symm.trans h'
  simp only [traceDet_map, Reed.traceDet_mat, Prod.map_apply, Prod.mk.injEq] at e
  exact Token.ext (Reed.ext (neg_injective (s.i.injective e.2)) (s.i.injective e.1))

theorem solves_down (q : Token t) : (down t).Solves q q.p.mat := by
  simp only [Solves, down, bfold_one]
  rfl

def SolvesB (q : Token t) (r : Row) (δ : GL2 (B K r)) : Prop :=
  bfold (GL2.map (B.map r s.σ)) s.n δ = GL2.map (B.map r s.i) (q.loc r).mat

theorem solves_block {q δ} (h : s.Solves q δ) (r) :
    s.SolvesB q r (GL2.map (B.diag r) δ) := by
  unfold Solves at h
  unfold SolvesB
  rw [← glmap_bfold s.σ _ (fun x => (B.map_diag ..).symm),h,Token.loc,← Reed.map_mat]
  ext <;> simp

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
