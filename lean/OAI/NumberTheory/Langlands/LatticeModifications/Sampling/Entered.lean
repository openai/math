module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lantern.Echo
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lead

/-! # Entering a lamp with given leading terms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
open Shape MulOpposite Filter _root_.Topology
open scoped Ultra

variable {l : Lantern H} {t : unitBall F.K}

def Lantern.notes (l : Lantern H) (f : l.lift F) : Vec d F.K :=
  fun i => (f (l.raw.S i) : unitBall F.K)

namespace Wick

def Entered (k : Wick l) (q : ℝ) (x : Y.space F.ring) (v : Vec d F.K) : Prop :=
  ∃ f, l.Hosts x f ∧ Lead v (l.notes f) ∧ k.mask.Light q f

variable {k : Wick l} {q p : ℝ} {v : Vec d F.K} {x : Y.space F.ring}

lemma Entered.mono (h : k.Entered q x v) (le : q ≤ p) : k.Entered p x v :=
  let ⟨f,e,a,g⟩ := h
  ⟨f,e,a,fun b hb => (g b hb).trans le⟩

lemma Entered.red (h : k.Entered q x v) :
    Y.space.map F.red x = Y.spIncl.app l.root.pt :=
  let ⟨_,e,_⟩ := h
  e.red

def Stable (k : Wick l) (r : Reading D O) (t : unitBall F.K) (δ : ℝ) : Prop :=
  ∀ ⦃a b : Ping Y r F⦄, Ping.Duet t δ a b →
    ∀ {q}, k.bright ≤ q → ∀ {v}, (∀ i, ‖t‖ < ‖v i‖) →
      k.Entered q a.x v → k.Entered q b.x v

lemma stable [ChartedAPI R.k] [UltraCharted R.k] (k : Wick l) (hm : PerfectQP (R.meadow σ))
    (hy : Y.Valid) (ht : t ≠ 0) (hk : 0 < k.bright) :
    ∀ᶠ δ in atTop, k.Stable r t δ := by
  have w := eventually_all.mpr fun i =>
    l.lift_echo (r := r) hm hy ht (l.raw.S i) (norm_pos_iff.mpr ht)
  have c := eventually_all.mpr fun a : k.mask.eqs => l.lift_echo (r := r) hm hy ht a hk
  filter_upwards [w,c,Ping.plateau (r := r) hm hy ht] with δ w c stay a b h q k v tall e
  obtain ⟨f,hf,u,light⟩ := e
  obtain ⟨g,hg⟩ := l.hosts _ ((stay a b h).symm.trans hf.red)
  refine ⟨g,hg,u.trans (fun i => ?_),fun m hm => ?_⟩
  · rw [← u.norm]
    exact (w i a b h f g hf hg).trans (tall i)
  · let x : F.K := (f m : unitBall F.K)
    let y : F.K := (g m : unitBall F.K)
    change ‖y‖ ≤ q
    rw [← sub_add_cancel y x]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le ((c ⟨m,hm⟩ b a h.symm g f hg hf).le.trans k) (light m hm))

end Wick
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
