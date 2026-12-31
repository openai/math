module

public import OAI.NumberTheory.Langlands.ULPlan.Columns
public import OAI.NumberTheory.Langlands.ULPlan.ConsoleBasic

/-!
# Column calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

open Filter

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]

open bipro

variable {J K : Type*} [Finite J] [Finite K]

namespace Console

variable {P} {X : J → P.cat} {Y : K → P.cat} {Z : P.cat}
  {x : J → ∀ i, C i} {y : K → ∀ i, C i} {z : ∀ i, C i}
  (a : ∀ j, P.Console (X j) (x j)) (b : ∀ k, P.Console (Y k) (y k))
  (c : P.Console Z z)

theorem sends_proj (j : J) :
    (array a).Sends (a j) (fun i => proj (fun k => x k i) j) (proj X j) :=
  ⟨_, P.q.carries_proj_bipro (fun k => (a k).peak) j, fun i =>
    (P.eval i).carries_proj_bipro (fun k => (a k).side i) j⟩

theorem sends_incl (j : J) :
    (a j).Sends (array a) (fun i => incl (fun k => x k i) j) (incl X j) :=
  ⟨_, P.q.carries_incl_bipro (fun k => (a k).peak) j, fun i =>
    (P.eval i).carries_incl_bipro (fun k => (a k).side i) j⟩

theorem sends_into_array_iff (f : ∀ i, Mor (z i) (bipro fun j => x j i)) (F : Mor Z (bipro X)) :
    c.Sends (array a) f F ↔
      ∀ j, c.Sends (a j) (fun i => f i ≫ₐ proj (fun k => x k i) j) (F ≫ₐ proj X j) := by
  refine ⟨fun h j => h.seq (sends_proj a j), fun h => ?_⟩
  have hf := c.sends_takeMor (array a) f
  have e : F = _ := ext_in fun j => (h j).unique (hf.seq (sends_proj a j))
  exact e.symm ▸ hf

theorem sends_from_array_iff (f : ∀ i, Mor (bipro fun j => x j i) (z i)) (F : Mor (bipro X) Z) :
    (array a).Sends c f F ↔
      ∀ j, (a j).Sends c (fun i => incl (fun k => x k i) j ≫ₐ f i) (incl X j ≫ₐ F) := by
  refine ⟨fun h j => (sends_incl a j).seq h, fun h => ?_⟩
  have hf := (array a).sends_takeMor c f
  have e : F = _ := ext_out fun j => (h j).unique ((sends_incl a j).seq hf)
  exact e.symm ▸ hf

theorem sends_array_iff_entry
    (f : ∀ i, Mor (bipro fun j => x j i) (bipro fun k => y k i)) (F : Mor (bipro X) (bipro Y)) :
    (array a).Sends (array b) f F ↔
      ∀ k j, (a j).Sends (b k) (fun i => entry (f i) k j) (entry F k j) := by
  simp only [sends_into_array_iff, sends_from_array_iff, entry]

theorem sends_matrix
    {f : ∀ i k j, Mor (x j i) (y k i)} {F : ∀ k j, Mor (X j) (Y k)}
    (h : ∀ k j, (a j).Sends (b k) (fun i => f i k j) (F k j)) :
    (array a).Sends (array b) (fun i => matrix (f i)) (matrix F) := by
  simpa only [sends_array_iff_entry, entry_matrix]

theorem sends_lift {f : ∀ i j, Mor (z i) (x j i)} {F : ∀ j, Mor Z (X j)}
    (h : ∀ j, c.Sends (a j) (fun i => f i j) (F j)) :
    c.Sends (array a) (fun i => bipro.lift (f i)) (bipro.lift F) := by
  simpa only [sends_into_array_iff, lift_proj]

theorem sends_desc {f : ∀ i j, Mor (x j i) (z i)} {F : ∀ j, Mor (X j) Z}
    (h : ∀ j, (a j).Sends c (fun i => f i j) (F j)) :
    (array a).Sends c (fun i => bipro.desc (f i)) (bipro.desc F) := by
  simpa only [sends_from_array_iff, incl_desc]

theorem sends_map {Y : J → P.cat} {y : J → ∀ i, C i} (b : ∀ j, P.Console (Y j) (y j))
    {f : ∀ i j, Mor (x j i) (y j i)} {F : ∀ j, Mor (X j) (Y j)}
    (h : ∀ j, (a j).Sends (b j) (fun i => f i j) (F j)) :
    (array a).Sends (array b) (fun i => bipro.map (f i)) (bipro.map F) := by
  simp only [sends_into_array_iff, map_proj]
  exact fun j => (sends_proj a j).seq (h j)

end Console

theorem sends_array_map (X Y : J → P.cat) (f : ∀ i j, Mor ((X j).rep i) ((Y j).rep i)) :
    (P.arrayConsole X).Sends (P.arrayConsole Y) (fun i => bipro.map (f i))
      (bipro.map fun j => P.map _ _ (fun i => f i j)) :=
  Console.sends_map _ _ (fun _ => P.unitConsole_sends ..)

theorem sends_row_map (J : Type*) [Finite J] (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (P.rowConsole J X).Sends (P.rowConsole J Y) (fun i => bipro.map (fun _ => f i))
      (bipro.map fun _ => P.map _ _ f) :=
  P.sends_array_map _ _ _

theorem columns_push (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (p : ∀ i, Sb (copies J (X.rep i))) :
    P.columns Y (fun i => (bipro.map (fun _ => f i)).push (p i)) =
      (bipro.map fun _ => P.map _ _ f).push (P.columns X p) :=
  (P.sends_row_map J X Y f).push p

theorem columns_pull (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (p : ∀ i, Sb (copies J (Y.rep i))) :
    P.columns X (fun i => (bipro.map (fun _ => f i)).pull (p i)) =
      (bipro.map fun _ => P.map _ _ f).pull (P.columns Y p) :=
  (P.sends_row_map J X Y f).pull p

end OAI.NumberTheory.Langlands.ULPlan
