module

public import OAI.NumberTheory.Langlands.Param.FixedDefs
public import OAI.NumberTheory.Langlands.Representative
import OAI.NumberTheory.Langlands.FactorRep
import OAI.NumberTheory.Langlands.FRep.FixedHom

/-!
# Fixed spaces of parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G]
  (P Q : Param G) (S : Subgroup G)

@[simp] theorem fixedDim_zero : (0 : Param G).fixedDim S = 0 :=
  (rep_zero.fixedDim S).trans (FRep.fixedDim_zero S)

@[simp] theorem fixedDim_one : (1 : Param G).fixedDim S = 1 :=
  (rep_one.fixedDim S).trans (FRep.fixedDim_one S)

@[simp] theorem fixedDim_add : (P + Q).fixedDim S = P.fixedDim S + Q.fixedDim S :=
  ((P.rep_add Q).fixedDim S).trans (FRep.fixedDim_prod ..)

/-- The additive map for `fixedDim`. -/
def fixedDimHom : Param G →+ ℕ where
  toFun x := x.fixedDim S
  map_zero' := fixedDim_zero ..
  map_add' _ _ := fixedDim_add ..

@[simp] theorem fixedDimHom_apply (x : Param G) : (fixedDimHom S) x = x.fixedDim S := rfl

@[simp] theorem fixedDim_sum {ι : Type*} (s : Finset ι) (p : ι → Param G) :
    (∑ i ∈ s, p i).fixedDim S = ∑ i ∈ s, (p i).fixedDim S :=
  map_sum (fixedDimHom S) p s

@[simp] theorem fixedDim_multiset_sum (s : Multiset (Param G)) :
    s.sum.fixedDim S = (s.map (·.fixedDim S)).sum :=
  map_multiset_sum (fixedDimHom S) s

@[simp] theorem fixedDim_nsmul (n : ℕ) (x : Param G) :
    (n • x).fixedDim S = n * x.fixedDim S :=
  map_nsmul (fixedDimHom S) n x

@[simp] theorem fixedDim_natCast (n : ℕ) : (n : Param G).fixedDim S = n := by
  rw [← nsmul_one, fixedDim_nsmul, fixedDim_one, mul_one]

@[simp] theorem fixedDim_bot : P.fixedDim ⊥ = P.dim :=
  P.rep.fixedDim_bot

theorem fixedDim_top : P.fixedDim ⊤ = (1 : Param G).homDim P :=
  ((rep_one.homDim (.refl _)).trans P.rep.homDim_one_left).symm

theorem fixedDim_antitone : Antitone P.fixedDim :=
  P.rep.fixedDim_antitone

theorem fixedDim_monotone : Monotone (fun A : Param G => A.fixedDim S) := by
  rintro A B ⟨C, rfl⟩
  dsimp only
  rw [fixedDim_add]
  exact le_self_add

@[simp] theorem trivialOn_zero : (0 : Param G).TrivialOn S := by
  rw [← fixedDim_eq_dim]
  simp

@[simp] theorem trivialOn_one : (1 : Param G).TrivialOn S := by
  rw [← fixedDim_eq_dim]
  simp

@[simp] theorem trivialOn_add :
    (P + Q).TrivialOn S ↔ P.TrivialOn S ∧ Q.TrivialOn S := by
  have := P.fixedDim_le S
  have := Q.fixedDim_le S
  rw [← fixedDim_eq_dim, ← fixedDim_eq_dim, ← fixedDim_eq_dim, fixedDim_add, dim_add]
  omega

@[simp] theorem trivialOn_natCast (n : ℕ) : (n : Param G).TrivialOn S := by
  rw [← fixedDim_eq_dim]
  simp

section

variable {P Q S}

theorem TrivialOn.add (hp : P.TrivialOn S) (hq : Q.TrivialOn S) :
    (P + Q).TrivialOn S :=
  (trivialOn_add ..).mpr ⟨hp, hq⟩

theorem TrivialOn.mono {T : Subgroup G} (hp : P.TrivialOn S) (h : T ≤ S) :
    P.TrivialOn T :=
  h.trans hp

theorem TrivialOn.of_le (hq : Q.TrivialOn S) (h : P ≤ Q) : P.TrivialOn S := by
  obtain ⟨R, rfl⟩ := h
  exact ((trivialOn_add ..).mp hq).1

theorem TrivialOn.char_mul (hp : P.TrivialOn S) {g : G} (hg : g ∈ S) (h : G) :
    P.char (g * h) = P.char h := by
  rw [← char_rep]
  exact congr_arg (LinearMap.trace ℂ P.rep) (show P.rep.ρ (g * h) = P.rep.ρ h from by
    rw [map_mul, show P.rep.ρ g = 1 from hp hg, one_mul])

theorem TrivialOn.char (hp : P.TrivialOn S) {g : G} (hg : g ∈ S) : P.char g = P.dim := by
  simpa using hp.char_mul hg 1

end

@[simp] theorem trivialOn_top : P.TrivialOn ⊤ ↔ P = P.dim := by
  constructor
  · intro hp
    exact ext (funext fun g => by simpa using hp.char (show g ∈ (⊤ : Subgroup G) from trivial))
  · intro h
    rw [h]
    simp

@[simp] theorem trivialOn_bot : P.TrivialOn ⊥ :=
  bot_le

theorem trivialOn_sup (T : Subgroup G) :
    P.TrivialOn (S ⊔ T) ↔ P.TrivialOn S ∧ P.TrivialOn T :=
  sup_le_iff

variable [S.Normal]

theorem rep_fixed : (P.fixed S).rep.Iso (P.rep.fixed S) :=
  (P.semisimple_rep.sub _).rep_toParam _

@[simp] theorem fixed_zero : (0 : Param G).fixed S = 0 :=
  (trivialOn_zero S).fixed

@[simp] theorem fixed_one : (1 : Param G).fixed S = 1 :=
  (trivialOn_one S).fixed

@[simp] theorem fixed_natCast (n : ℕ) : (n : Param G).fixed S = n :=
  (trivialOn_natCast S n).fixed

@[simp] theorem fixed_add : (P + Q).fixed S = P.fixed S + Q.fixed S := by
  apply ext
  rw [char_add, char_fixed, char_fixed, char_fixed, ← FRep.char_prod]
  exact (((P.rep_add Q).fixed S).trans (FRep.fixed_prod ..)).char

/-- The additive map for `fixed`. -/
def fixedHom : Param G →+ Param G where
  toFun x := x.fixed S
  map_zero' := fixed_zero ..
  map_add' _ _ := fixed_add ..

@[simp] theorem fixedHom_apply (x : Param G) : (fixedHom S) x = x.fixed S := rfl

@[simp] theorem fixed_sum {ι : Type*} (s : Finset ι) (p : ι → Param G) :
    (∑ i ∈ s, p i).fixed S = ∑ i ∈ s, (p i).fixed S :=
  map_sum (fixedHom S) p s

@[simp] theorem fixed_multiset_sum (s : Multiset (Param G)) :
    s.sum.fixed S = (s.map (·.fixed S)).sum :=
  map_multiset_sum (fixedHom S) s

@[simp] theorem fixed_nsmul (n : ℕ) (x : Param G) :
    (n • x).fixed S = n • x.fixed S :=
  map_nsmul (fixedHom S) n x

theorem fixed_monotone : Monotone (fun A : Param G => A.fixed S) := by
  rintro A B ⟨C, rfl⟩
  dsimp only
  rw [fixed_add]
  exact le_self_add

theorem fixed_le : P.fixed S ≤ P :=
  (embeds_rep_iff ..).mp ((P.rep_fixed S).embeds.trans (P.rep.embeds_fixed S))

@[simp] theorem trivialOn_fixed : (P.fixed S).TrivialOn S := by
  rw [← fixedDim_eq_dim, fixedDim, (P.rep_fixed S).fixedDim]
  exact ((P.rep.fixed S).fixedDim_eq_dim _ |>.mpr
    (P.rep.le_ker_fixed S)).trans (P.dim_fixed S).symm

theorem le_fixed : Q ≤ P.fixed S ↔ Q ≤ P ∧ Q.TrivialOn S := by
  constructor
  · intro h
    exact ⟨h.trans (P.fixed_le S), (P.trivialOn_fixed S).of_le h⟩
  · rintro ⟨h, ht⟩
    rw [← ht.fixed]
    exact fixed_monotone S h

@[simp] theorem fixed_fixed : (P.fixed S).fixed S = P.fixed S :=
  (P.trivialOn_fixed S).fixed

theorem fixed_le_fixed {T : Subgroup G} [T.Normal] (h : T ≤ S) :
    P.fixed S ≤ P.fixed T :=
  (le_fixed ..).mpr ⟨P.fixed_le S, (P.trivialOn_fixed S).mono h⟩

theorem fixed_sup (T : Subgroup G) [T.Normal] :
    P.fixed (S ⊔ T) = (P.fixed S).fixed T := by
  apply eq_of_forall_le_iff
  intro
  rw [le_fixed, le_fixed, le_fixed, trivialOn_sup, and_assoc]

theorem fixed_top : P.fixed ⊤ = P.fixedDim ⊤ := by
  simpa using (trivialOn_top _).mp (P.trivialOn_fixed ⊤)

@[simp] theorem fixed_bot : P.fixed ⊥ = P :=
  P.trivialOn_bot.fixed

theorem Simple.fixed_eq_zero {P : Param G} (hp : P.Simple) (h : ¬ P.TrivialOn S) :
    P.fixed S = 0 :=
  (hp.eq_zero_or_eq_of_le (P.fixed_le S)).resolve_right (mt (P.fixed_eq_self S).mp h)

theorem factors_fixed [DecidablePred (fun A : Param G => A.TrivialOn S)] :
    (P.fixed S).factors = P.factors.filter (fun A => A.TrivialOn S) := by
  induction P using simple_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | simple A ha =>
    by_cases ht : A.TrivialOn S
    · simp [ht.fixed, ha.factors, Multiset.filter_singleton, ht]
    · simp [ha.fixed_eq_zero S ht, ha.factors, Multiset.filter_singleton, ht]

end OAI.NumberTheory.Langlands.Param
