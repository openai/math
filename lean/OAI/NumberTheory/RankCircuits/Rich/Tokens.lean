module
public import OAI.NumberTheory.RankCircuits.Rich.Space
public import OAI.NumberTheory.EllipticRank.Oracle.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
variable {G : Scale} {I J : Obj}

def Penalty (f : I → G.R) := Reward (fun i => - f i)
def TwoWay (f : I → G.R) := Reward f ∧ Penalty f

section
variable (α : I → Type u) {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]

/-- Richly cover by a fixed nonempty token. -/
structure TokenRack where
  T : Obj.{3}
  ne : Nonempty T
  get : ∀ i, T → α i
  rich {J : Obj.{3}} (f : J → I) (t : J → T) :
    IsInternal f → IsInternal t → Richly (fun j => get (f j) (t j))
  surj (i) : Function.Surjective (get i)

/-- Enough for certain optimization tasks; see Rich.Optimization. -/
def Stocked := Nonempty (TokenRack α)

/-- Richly presentation (also surjective on rich families). -/
structure TokenMint extends TokenRack α where
  lift {J : Obj.{3}} (f : J → I) (x : ∀ j, α (f j)) :
    IsInternal f → Richly x → ∃ t : J → T, IsInternal t ∧ x = fun j => get (f j) (t j)

/-- Stronger — can also get trajectories; see Rich.Path. -/
def Minted := Nonempty (TokenMint α)

variable {α}

theorem Minted.stocked (h : Minted α) : Stocked α := h.map TokenMint.toTokenRack

def TokenRack.pull (h : TokenRack α) (f : J → I) (hf : IsInternal f := by is_internal) :
    TokenRack (fun j => α (f j)) where
  T := h.T
  ne := h.ne
  get j := h.get (f j)
  rich _ t hg ht := h.rich _ t (IsInternal.comp hf hg) ht
  surj _ := h.surj _

theorem Stocked.pull (h : Stocked α) (f : J → I) (hf : IsInternal f := by is_internal) :
    Stocked (fun j => α (f j)) := Nonempty.map (fun q => q.pull f hf) h

def TokenMint.pull (h : TokenMint α) (f : J → I) (hf : IsInternal f := by is_internal) :
    TokenMint (fun j => α (f j)) where
  toTokenRack := h.toTokenRack.pull f hf
  lift _ x hg := h.lift _ x (IsInternal.comp hf hg)

theorem Minted.pull (h : Minted α) (f : J → I) (hf : IsInternal f := by is_internal) :
    Minted (fun j => α (f j)) := Nonempty.map (fun q => q.pull f hf) h

theorem Minted.of_probe [Testable I] (h : ∀ (P : Probe) (r : P ⟶ᵢ I),
    Minted (fun i => α (r i))) : Minted α := by
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := I)
  exact Eq.mp (congrArg (fun g : I → I => Minted (fun i => α (g i))) (funext e))
    ((h P r).pull s)

end
end OAI.NumberTheory.RankCircuits.NSA
