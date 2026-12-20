/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.NSA.Slow

register_simp_attr whisk_ops

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

open Filter Growth

namespace Whisk
universe u v

@[ext] structure Test where
  run : ℝˢ → Prop

/-- Swell, plus the base case `q=2`. -/
def check : Filter ℝˢ := pure 2 ⊔ Swell

def Approximates {I : Sort*} (f : I → Test) (e : I → ℝˢ) : Prop :=
  ∀ᶠ q in check, ∀ i, (f i).run q ↔ e i ≺ₐ[q] 1

def space : Space where
  Carrier := Test
  plot f := ∃ e, Plot e ∧ Approximates f e
  empty h _ := ⟨fun _ => 0, by legal, Eventually.of_forall fun _ i => (h ⟨i⟩).elim⟩
  reindex := by
    rintro I J x ⟨e,he,h⟩ r
    exact ⟨_,he.reindex r,h.mono fun _ u j => u (r j)⟩
  patch := by
    classical
    rintro I p x y z ⟨e,le,he⟩ ⟨d,ld,hd⟩ h k
    refine ⟨fun i => if i ∈ p then e i else d i, by legal, ?_⟩
    refine (he.and hd).mono ?_
    rintro q ⟨xe,yd⟩ i
    beta_reduce
    split
    · rename_i hi; rw [h _ hi]; exact xe _
    · rename_i hi; rw [k _ hi]; exact yd _

instance : Law Test space where code := id


theorem witness {I : Obj} [Testable I] {f : I → Test} (lf : Legal f) :
    ∃ d, Legal d ∧ Approximates f d := by
  obtain ⟨J,r,s,eq⟩ := Testable.exists_retract (A := I)
  have w : Plot (fun j => f (r j)) := by legal
  change ∃ e, Plot e ∧ Approximates (fun j => f (r j)) e at w
  obtain ⟨e,le,h⟩ := w
  have : Legal e := le.asLegal
  exact ⟨fun i => e (s i),by legal,h.mono fun q e i => by simpa only [eq] using e (s i)⟩

theorem overspill {p : ℝˢ → Prop} (lf : Legal (Test.mk p)) (h : p 2) : ∀ᶠ q in Swell, p q := by
  have h0 := horizonN_gt 0
  obtain ⟨i⟩ : Nonempty (HFin horizonN) := by standardize with h0; exact ⟨⟨_,h0⟩⟩
  obtain ⟨d,_,b⟩ := witness (f := fun _ : HFin horizonN => Test.mk p) (by legal)
  obtain ⟨e,s⟩ := eventually_sup.mp b
  filter_upwards [s,swell_tiny (((eventually_pure.mp e) i).mp h)] with q e t using (e i).mpr t

namespace Test

def const (p : Prop) : Test := ⟨fun _ => p⟩

def both (a b : Test) : Test := ⟨fun q => a.run q ∧ b.run q⟩

def either (a b : Test) : Test := ⟨fun q => a.run q ∨ b.run q⟩

@[legal] theorem legal_const : Legal const := by
  classical
  legal_intro I p lp
  exact ⟨fun i => if p i then 0 else 1, by legal, Eventually.of_forall (by
    intro q i
    change p i ↔ (if p i then 0 else 1) ≺ₐ[q] 1
    split <;> trop)⟩


@[legal] theorem legal_both : Legal both := by
  legal_intro I a la b lb
  obtain ⟨e,le,he⟩ := witness la.asLegal
  obtain ⟨d,ld,hd⟩ := witness lb.asLegal
  refine ⟨fun i => max |e i| |d i|,by legal,(he.and hd).mono ?_⟩
  rintro q ⟨xe,yd⟩ i
  change (a i).run q ∧ (b i).run q ↔ max |e i| |d i| ≺ₐ[q] 1
  rw [xe,yd]
  trop

@[legal] theorem legal_either : Legal either := by
  legal_intro I a la b lb
  obtain ⟨e,le,he⟩ := witness la.asLegal
  obtain ⟨d,ld,hd⟩ := witness lb.asLegal
  refine ⟨fun i => min |e i| |d i|,by legal,(he.and hd).mono ?_⟩
  rintro q ⟨xe,yd⟩ i
  change (a i).run q ∨ (b i).run q ↔ min |e i| |d i| ≺ₐ[q] 1
  rw [xe,yd]
  trop

def all {ι : Sort u} (f : ι → Test) : Test := ⟨fun q => ∀ i, (f i).run q⟩

def some {ι : Sort u} (f : ι → Test) : Test := ⟨fun q => ∃ i, (f i).run q⟩

variable {I : Probe}

private theorem sigma {J : I ⟶ᵢ fixed (Type u)} [∀ i, Testable (J i)]
    {f : ∀ i, Obj.El (J i) → Test} (lf : Plot f) :
    ∃ e : ∀ i, J i ⟶ᵢ ℝˢ, Legal e ∧
    ∀ᶠ q in check, ∀ i j, (f i j).run q ↔ e i j ≺ₐ[q] 1 := by
  have : Legal f := lf.asLegal
  obtain ⟨d,ld,hd⟩ := witness (f := fun p : ISigma J => f (ISigma.fst p) (ISigma.snd p)) (by legal)
  obtain ⟨d,rfl⟩ := ld.internal
  refine ⟨curryISigma d,by legal,hd.mono fun q e i j => ?_⟩
  have u := e (ISigma.mk i j)
  beta_reduce at u
  rw [ISigma.apply_mk f] at u
  rwa [show curryISigma d i j = d (ISigma.mk i j) by standardize; rfl]

section

variable {J : Obj.{u}}

@[internal] private def peak (d : J ⟶ᵢ ℝˢ) : ℝˢ :=
  ★(sSup (insert (0:ℝ) (Set.range fun j => min |d j| 1)))

@[internal] private def valley (d : J ⟶ᵢ ℝˢ) : ℝˢ :=
  ★(sInf (insert (1:ℝ) (Set.range fun j => |d j|)))


private theorem peak_tiny (q) (d : J ⟶ᵢ ℝˢ) :
    peak d ≺ₐ[q] 1 ↔ ∀ j, d j ≺ₐ[q] 1 := by
  have eq (x) : peak d ≤ x ↔ 0 ≤ x ∧ ∀ j, min |d j| 1 ≤ x := by
    standardize
    rw [csSup_le_iff _ (Set.insert_nonempty ..)]
    · simp
    · exact ⟨1,by simp [upperBounds]⟩
  obtain ⟨h,g⟩ := (eq _).mp le_rfl
  constructor
  · intro a j; trop only [g j,a]
  intro e
  by_contra a
  have := (eq (peak d / 2)).mpr ⟨by trop, fun j => by trop only [e j,a,h]⟩
  trop

private theorem valley_tiny [Testable J] (q) (d : J ⟶ᵢ ℝˢ) :
    valley d ≺ₐ[q] 1 ↔ ∃ j, d j ≺ₐ[q] 1 := by
  have eq (x) : x ≤ valley d ↔ x ≤ 1 ∧ ∀ j, x ≤ |d j| := by
    standardize
    rw [le_csInf_iff _ (Set.insert_nonempty ..)]
    · simp
    · exact ⟨0,by simp [lowerBounds]⟩
  have a := (eq 0).mpr ⟨by trop, fun _ => by trop⟩
  constructor
  · intro h
    have k : valley d < 1 := by trop
    have fin : HFinite J := Testable.finite
    obtain ⟨j,e⟩ : ∃ j, |d j| = valley d := by
      standardize with fin k
      have z := (Set.insert_nonempty ..).csInf_mem ((Set.finite_range fun j => |d j|).insert 1)
      exact Or.resolve_left z k.ne
    exact ⟨j,by trop⟩
  · rintro ⟨j,e⟩
    trop only [a,e,((eq _).mp le_rfl).2 j]

end


@[legal] theorem legal_all : Legal (fun (J : Obj.{u}) [Testable J] => @all J) := by
  legal_intro I J lJ t _t f lf
  obtain ⟨J,rfl⟩ := lJ.internal
  obtain ⟨e,le,h⟩ := sigma lf
  refine ⟨fun i => peak (e i),by legal,h.mono fun q b i => ?_⟩
  beta_reduce
  rw [peak_tiny]
  exact forall_congr' (b i)

@[legal] theorem legal_all_prop : Legal (fun J : Prop => @all J) := by
  classical
  have eq (p : Prop) (f : p → Test) :
      all f = if h : p then f h else const True := by
    ext q; split
    · exact ⟨fun k => k (by assumption), fun e _ => e⟩
    · exact ⟨fun _ => trivial, fun _ a => (by assumption : ¬p) a |>.elim⟩
  simp_rw [show (fun J : Prop => @all J) = fun J f => _ from
    funext fun _ => funext (eq _)]
  legal

@[legal] theorem legal_some : Legal (fun (J : Obj.{u}) [Testable J] => @some J) := by
  legal_intro I J lJ t _t f lf
  obtain ⟨J,rfl⟩ := lJ.internal
  obtain ⟨e,le,h⟩ := sigma lf
  refine ⟨fun i => valley (e i),by legal,h.mono fun q b i => ?_⟩
  beta_reduce
  rw [valley_tiny]
  exact exists_congr (b i)

@[legal] theorem legal_some_prop : Legal (fun J : Prop => @some J) := by
  classical
  have eq (p : Prop) (f : p → Test) :
      some f = if h : p then f h else const False := by
    ext q; split
    · exact ⟨fun ⟨_,k⟩ => k, fun e => ⟨by assumption,e⟩⟩
    · exact ⟨fun ⟨w,_⟩ => (by assumption : ¬p) w, fun n => False.elim n⟩
  simp_rw [show (fun J : Prop => @some J) = fun J f => _ from
    funext fun _ => funext (eq _)]
  legal
