module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-! # Open margin of spacing for separated footprints -/

noncomputable section

open Set Topology Filter MeasureTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drift
open FieldSetup Wall Plaque MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {B : Shape (l.roster Unit)}

@[expose] public def tube (y : B.Coast) (f : l.geometry.Foot) :=
  letI := l.action; f.tube (stab y)

variable [HaveLocale] (r : Tray l B)
  (read : ∀ i, Reads (r.root i) (r.foot i))
  (dj : ∀ {i j}, i ≠ j → r.root i = r.root j →
    Disjoint (closure (tube (r.root i) (r.foot i)))
      (closure (tube (r.root j) (r.foot j))))

def domain (i : r.ι) : Set l.Window :=
  closure (r.foot i).mask ×ˢ ((stab (r.root i) : Set l.J) ×ˢ univ)

def clears (i j : r.ι) : Set (l.Window × l.Window) :=
  {z | l.view (r.foot i).base z.1 = l.view (r.foot j).base z.2 → i = j ∧ z.1 = z.2}

lemma compact (i : r.ι) : IsCompact (domain r i) :=
  letI := l.action; letI := l.geometry_OK.compact
  (r.foot i).mask.isJordan.compact.prod ((stab_isCO _).isCompact.prod isCompact_univ)

lemma open_clears (i j : r.ι) : IsOpen (clears r i j) := by
  let := l.action; have ok := l.geometry_OK
  by_cases n : i = j
  · subst j
    simp only [clears,true_and]
    exact ok.open_reads.preimage (continuous_const (y := (r.foot i).base) |>.prodMk continuous_id')
  · simp only [clears,n,false_and]
    exact isOpen_ne_fun ((ok.continuous_view _).comp continuous_fst)
      ((ok.continuous_view _).comp continuous_snd)

lemma tube_eq (i : r.ι) :
    closure (tube (r.root i) (r.foot i)) = l.view (r.foot i).base '' domain r i :=
  letI := l.action; l.geometry_OK.closure_tube (stab_isCO _) _

include read dj

lemma clears_edge {i j} (e : r.root i = r.root j) :
    domain r i ×ˢ domain r j ⊆ clears r i j := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩ eq
  by_cases n : i = j
  · subst j; exact ⟨rfl, read i ha hb eq⟩
  · have h := dj n e
    rw [tube_eq,tube_eq] at h
    exact (disjoint_left.mp h ⟨a,ha,eq⟩ ⟨b,hb,rfl⟩).elim

lemma eventually_clears :
    ∀ᶠ g : Offset S.n F in 𝓝 1, ∀ i j, r.root i = r.root j →
      ∀ a ∈ domain r i, ∀ b ∈ domain r j, (a * (g,1,1), b) ∈ clears r i j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun e => ?_
  let := l.action; let := l.geometry_OK.topGroup
  let u (z : (l.Window × l.Window) × Offset S.n F) :=
    (z.1.1 * (z.2,1,1),z.1.2)
  have sub : ((domain r i ×ˢ domain r j) ×ˢ {1}) ⊆ u ⁻¹' clears r i j := by
    rintro ⟨⟨a,b⟩,_⟩ ⟨h,rfl⟩
    change (a * 1,b) ∈ clears r i j
    rw [mul_one]
    exact clears_edge r read dj e h
  obtain ⟨_,V,_,o,t,v,d⟩ := generalized_tube_lemma ((compact r i).prod (compact r j))
    isCompact_singleton ((open_clears r i j).preimage (show Continuous u by unfold u; fun_prop)) sub
  filter_upwards [o.mem_nhds (v rfl)] with g hg a ha b hb
  exact @d ((a,b),g) ⟨t ⟨ha,hb⟩,hg⟩

public lemma Tray.spaced_of {A} (mem : ∀ i, r.root i ∈ A) :
    ∃ V, r.Spaced A V := by
  obtain ⟨V,n,clear⟩ := eventually_iff_exists_mem.mp (eventually_clears r read dj)
  refine ⟨V,mem,n,read,?_,?_⟩
  · rintro i g hg j h hh e ⟨w,k,v⟩ hw hk eq
    let := l.action; have ok := l.geometry_OK
    have eql : l.geometry.view (r.foot i).base ((g,k,v) * (w,1,1)) =
        l.geometry.view (r.foot j).base (h,1,1) := by
      unfold FieldSetup.Scope.view Tray.addr at eq
      rw [← ok.as_shift,ok.act] at eq
      rw [ok.as_shift]
      simpa [Prod.mk_mul_mk] using eq
    obtain ⟨rfl,eqw⟩ := clear w hw i j e (g,k,v)
      ⟨subset_closure hg,hk,trivial⟩ (h,1,1)
      ⟨subset_closure hh,(stab (r.root j)).one_mem,trivial⟩ eql
    exact ⟨rfl,congrArg Prod.fst eqw⟩
  · rintro i j ne e
    exact disjoint_left.mpr fun lab ha hb =>
      disjoint_left.mp (dj ne e)
        (show lab () ∈ closure (tube (r.root i) (r.foot i)) from subset_closure ha) (subset_closure hb)

end OAI.NumberTheory.Langlands.LatticeModifications.Drift
