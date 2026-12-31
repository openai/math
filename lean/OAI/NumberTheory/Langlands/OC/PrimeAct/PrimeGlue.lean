module

public import OAI.NumberTheory.Langlands.OC.PrimeAct.PrimeParse
public import OAI.NumberTheory.Langlands.OC.ResLoc
import OAI.NumberTheory.Langlands.SectorAPI

/-!
Glue a prime action by parsing at tower sectors.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace PrimeAct

variable {T : PlaceTower} {p : Nat.Primes} {n m : ℕ} {s : Scale} {B : Base}

abbrev Key.place (B : Base) (v : Key T p n) := B.place _ v.pl

theorem groups (B : Base) [B.Regular] (T : PlaceTower) (p : Nat.Primes) (n) :
    (B.prime p).Groups (fun v : Key T p n => v.place B) :=
  B.groups_prime (T.K n) p

theorem Key.sector (B : Base) [B.Regular] (v : Key T p n) : (v.place B).SectorOf (B.prime p) :=
  (groups B T p n).sector v

variable [∀ n (v : Key T p n), (v.place B).Central]
  [(B.prime p).Central] (r : Realization s B)
  {A C : Wire s} {M : Mat A.space C.space (QpBar p)}

abbrev Arr (p : Nat.Primes) [(B.prime p).Central] (A C : Wire s) :=
  Mor ((B.prime p).atL (r.obj A)) ((B.prime p).atL (r.obj C))

variable (T) in
def Stage (n : ℕ) (A C : Wire s) (M : Mat A.space C.space (QpBar p))
    (f : Arr r p A C) : Prop :=
  ∀ v : Key T p n, ∃ x, Parse v M x ∧
    (B.prime p).resL (v.place B) f = r.loc v.pl A C x

variable (T p) in
def glue : PrimeAct r p where
  map A C M := Classical.epsilon fun f => ∃ n, Stage T r n A C M f

variable {r} {f : Arr r p A C}

namespace Stage

theorem resL [LocalAPI] [B.R.SlopeTensor] (h : Stage T r n A C M f)
    {v : Key T p n} {x} (k : Parse v M x) :
    (B.prime p).resL (v.place B) f = r.loc v.pl A C x := by
  obtain ⟨y,z,e⟩ := h v
  exact e.trans ((r.loc_law v.pl).congr z.tame (z.uniq k))

theorem exists_of_parse [B.Regular] [B.R.Grouping]
    (h : ∀ v : Key T p n, ∃ x, Parse v M x) :
    ∃ f, Stage T r n A C M f := by
  choose x hx using h
  obtain ⟨g,e⟩ := (groups B T p n).exists_resL fun v => r.loc v.pl A C (x v)
  exact ⟨g, fun v => ⟨x v, hx v, e v⟩⟩

variable [PathAPI] [AdeleBoxBound] [B.Regular] [B.R.Grouping]

theorem up (h : Stage T r m A C M f) (u : m ≤ n) : Stage T r n A C M f := by
  intro v
  obtain ⟨x,z,e⟩ := h (v.lower u)
  refine ⟨_,Parse.up u z,?_⟩
  have he : (T.K m).toLField ≤ (T.K n).toLField := T.mono u
  have sec : (v.place B).SectorOf ((v.lower u).place B) := B.subsector he v.pl
  erw [← ((v.lower u).sector B).resL_trans sec (v.sector B), e]
  exact r.resL_loc (v := (v.lower u).pl) (w := v.pl) he rfl _ _ z.tame

variable [LocalAPI] [B.R.SlopeTensor]

theorem uniq (h : Stage T r m A C M f) {g} (k : Stage T r n A C M g) : f = g := by
  apply (groups B T p (max m n)).resL_ext
  intro v
  obtain ⟨_,z,e⟩ := h.up (le_max_left m n) v
  exact e.trans ((k.up (le_max_right m n)).resL z).symm

theorem eq (h : Stage T r n A C M f) : (glue T p r).map A C M = f := by
  have s : ∃ m, Stage T r m A C M ((glue T p r).map A C M) :=
    Classical.epsilon_spec (p := fun g => ∃ m, Stage T r m A C M g) ⟨f,n,h⟩
  obtain ⟨_,k⟩ := s
  exact k.uniq h

variable (r A C)

theorem of_parse (h : ∀ v : Key T p n, ∃ x, Parse v M x) :
    Stage T r n A C M ((glue T p r).map A C M) := by
  obtain ⟨f,k⟩ := exists_of_parse (r := r) (A := A) (C := C) h
  rwa [k.eq]

variable (T)

theorem often (h : M.Small) :
    ∀ᶠ n in atTop, Stage T r n A C M ((glue T p r).map A C M) := by
  obtain ⟨n,k⟩ := Parse.exists_stage T h
  exact (eventually_ge_atTop n).mono fun _ => (of_parse r A C k).up

theorem bound (h : M.Small) (c) (hc : M.AtMost c) :
    (B.prime p).HasBound ((glue T p r).map A C M) c := by
  obtain ⟨n,u⟩ := (often T r A C h).exists
  erw [(groups B T p n).hasBound_iff]
  intro v
  obtain ⟨_,z,e⟩ := u v
  rw [e]
  exact r.loc_bound v.pl A C z.tame (z.bound hc)

end Stage
end PrimeAct
end OAI.NumberTheory.Langlands.OC
