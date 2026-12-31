module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Gather
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Locks

/-!
# # Lifting through the packet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Ordnance Lamp Portico Filter

variable {R : Roster} [ReelBase R] {S S' : Shape R}
  {A : Ordnance S} {B : Ordnance S'}
  {σ τ : Type} [Finite σ] [Finite τ]
  (E : A.Edition τ) (d : Dial S' σ) (g : Chord (mate A B) σ A τ)
  (c : Current S S') (dot : Bows S S')
  (Y : (mate A B).Rig)
  {a b : ℕ} {q p : Eon} (lo : q.Valid S' a) (hi : p.Valid S b)
  (i : R.I) (δ : ℤ)

def Grips {n k : ℕ} {M : Model (.plain S k) A.T}
    {U : Space R.k} {src : U ⟶ M.space}
    (P : Arch M (.plain S' n) B.T src)
    (le : (q.l : ℕ∞) ≤ n) : Prop :=
  ∀ {O : Layer S} {X : Model O A.T} {V : Space R.k} {v : V ⟶ X.space}
    (s : Shift X v M src),
    (channel P s).Handy le lo hi i dot δ

def Winch (n : ℕ) : Prop :=
  ∀ (k : ℕ) {M : Model (.plain S k) A.T}
    {U : Space R.k} {src : U ⟶ M.space}
    (P : Arch M (.plain S' n) B.T src),
    Locks E d g c dot P →
    (∀ le, Grips dot lo hi i δ P le) →
      Conveys ((mate A B).alcove d) E.chart g c dot P Y

variable [SmithAPI R] [VNearAPI R.k] [ChartedAPI R.k] [PlateauAPI R]
  [Counter.TunnelAPI R.toGround] [ClearSky R] [Clamber S]
  [ScanAPI R] [ScreenAPI R] [Gather R]

lemma winch (Aok : A.Body) (Bok : (mate A B).Body)
    (pair : Paired c dot) (thin : Narrow c B.T)
    (packet : Packet Y.r dot i δ lo hi) :
    ∀ᶠ n : ℕ in atTop, Winch E d g c dot Y lo hi i δ n := by
  obtain ⟨ι,_,T,T',sep,work⟩ := packet
  obtain ⟨m,lift⟩ := Gather.lift dot Y.r Y.cell.holds.valid sep
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop q.l] with n e le
  have le' : (q.l : ℕ∞) ≤ n := by exact_mod_cast le
  intro k M U src P locks grips
  obtain ⟨X,v,big,spots⟩ := Probe.spots T' (max k A.floor)
  rw [max_le_iff] at big
  apply locks.of_screen Aok Bok pair thin Y _ X.reading ⟨v,big.2⟩ big.1
  intro _ _ _ s clean
  exact lift e clean (work X _ le' (grips le' s) spots)
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
