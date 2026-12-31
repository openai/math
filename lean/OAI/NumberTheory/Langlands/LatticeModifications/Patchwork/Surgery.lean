module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire

/-!
# Sewing an old year to a larger gear

Everything in the year except gear is preserved. Gear agrees
exactly on the old record by definition; elsewhere it takes the
new book over a common inventory, graded with the current
tray inventory (if unavailable, falls back to full new gear).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Patchwork

open Supply PIT Emission Filter

variable {K : Ac.{0}} [Tensor K]

section
variable {S : Script} (x : Year K S)

def rota : x.Buttons :=
  fun _ _ v => v.Rotor x.bench.rank

lemma rota_open (m : S.Record) (A) (v) (h : rota x m A v) :
    Fire.Open x.bench.rank v := by
  refine ⟨_,v,aid _,⟨aid _,?_⟩,h,?_⟩
  · simp
  · cases v; simp [Spigot.post]

end

section
variable {N : Ac.{0}} [Tensor N]

private lemma again {X Y : N} {ρ : N → ℝ} (e : X = Y)
    {v : Spigot X} (h : v.Rotor ρ) :
    ∃ w : Spigot Y, ArrowEq v.val w.val ∧ w.Rotor ρ := by
  cases e
  exact ⟨v,.rfl,h⟩
end

section
variable {S : Script} (x : Year K S)

lemma rota_stocks (h : Spigot.Supply x.bench.rank)
    (g : Graded x.bench.N Grade)
    (agree : ∀ m, (x.gear m).Covers g m.tray.kit.tokens) :
    x.Stocks (rota x) := by
  have covers {m n : S.Record} (e : n.Enlarges m) :
      (x.gear m).Covers (x.gear n) m.tray.kit.tokens :=
    (agree _).trans ((agree _).symm.mono (Finset.biUnion_subset_biUnion_of_subset_left _ e.sub))
  constructor
  · exact fun _ _ _ _ _ => h _
  · exact fun _ _ _ _ _ p => p.rank
  · exact fun _ _ _ _ => covers
  · exact fun _ _ _ _ e _ a _ v => again ((covers e).obj (.deg a)) v

/-- Only gear-coordinate changing. -/
@[implicit_reducible] def vary (g : S.Record → Graded x.bench.N Grade) :
    Year K S :=
  {x with gear := g}

end

section
variable {I : Type} {T : Theme I} (x : Years K T)

@[implicit_reducible] def replace (g : ∀ i, (T i).Record → Graded (x i).bench.N Grade) :
    Years K T :=
  fun i => vary (x i) (g i)

lemma flatten_bill [Serre.Available.{0}]
    (U : UFrame I) (F : Face) (m : T.Records) :
    (x.stage U).bill F m =
      ((replace x (fun i _ => (x i).gear (m i))).stage U).bill F m := rfl

lemma flatten_scene [Serre.Available.{0}]
    (U : UFrame I) (F : Face) (m : T.Records) :
    x.scene U F m = (replace x (fun i _ => (x i).gear (m i))).scene U F m :=
  congrArg (Playbill.scene · F.cone) (flatten_bill x U F m)

lemma replace_scene [Serre.Available.{0}]
    (U : UFrame I) (F : Face) (m : T.Records)
    (g : ∀ i, (T i).Record → Graded (x i).bench.N Grade)
    (e : ∀ i, (x i).gear (m i) = g i (m i)) :
    x.scene U F m = (replace x g).scene U F m := by
  refine (flatten_scene x U F m).trans (Eq.trans ?_ (flatten_scene (replace x g) U F m).symm)
  refine congrArg (fun z : Years K T => z.scene U F m) ?_
  exact congrArg (fun r => replace x (fun i _ => r i)) (funext e)

end

variable {I : Type} {T : Theme I} {U : UFrame I} {x : Years K T} {m : T.Records}

structure Sew (x : Years K T) (m : T.Records) where
  all : I → Tokens
  b : ∀ i, Book (x i).bench.N Token

namespace Sew

variable (s : Sew x m)

open scoped Classical in
def gear (i) (n : (T i).Record) :=
  if n = m i then (x i).gear n else
  (s.b i).grade (if n.tray.kit.tokens ⊆ s.all i then n.tray.kit.tokens else s.all i)

abbrev y : Years K T := replace x s.gear
abbrev buttons : s.y.Buttons := fun i => rota (s.y i)

lemma gear_old (i) : s.gear i (m i) = (x i).gear (m i) := by simp [gear]

lemma same [Serre.Available.{0}] (U : UFrame I) (F : Face) :
    x.scene U F m = s.y.scene U F m :=
  replace_scene _ _ _ _ _ fun i => (s.gear_old i).symm

/-- A yearly certificate of fixed-inventory exactness. -/
structure Fits (i : I) : Prop where
  sub : (m i).tray.kit.tokens ⊆ s.all i
  old : (x i).gear (m i) = (s.b i).grade (m i).tray.kit.tokens
  broad {A} : A ⊆ s.all i → ((s.b i).grade A).Covers ((s.b i).grade (s.all i)) A

lemma fits {i} {n : (T i).Record} (h : s.Fits i) (a : n.tray.kit.tokens ⊆ s.all i) :
    (s.y i).gear n = (s.b i).grade n.tray.kit.tokens := by
  change s.gear .. = _
  unfold gear
  rw [ite_eq_left a]
  split
  · rename_i e
    subst n
    exact h.old
  · rfl

lemma equipped {buttons : x.Buttons}
    (e : x.Equipped U buttons)
    (p : ∀ᶠ i in U.f, Spigot.Supply (x i).bench.rank)
    (h : ∀ᶠ i in U.f, s.Fits i) :
    s.y.Equipped U s.buttons where
  scenery := {e.scenery with}
  lamp := e.lamp
  stocks := by
    filter_upwards [p,h] with i f g
    apply rota_stocks (s.y i) f ((s.b i).grade (s.all i))
    intro n
    by_cases k : n.tray.kit.tokens ⊆ s.all i
    · rw [s.fits g k]; exact g.broad k
    · have : n ≠ m i := fun d => k (d.symm ▸ g.sub)
      simp only [replace,vary,gear,ite_eq_right this,ite_eq_right k]
      exact .refl ..
  roomy := {e.roomy with}

end Sew

end OAI.NumberTheory.Langlands.LatticeModifications.Patchwork
