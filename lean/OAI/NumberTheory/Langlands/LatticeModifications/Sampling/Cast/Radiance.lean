module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cast

/-! # Matching shell nodes with reads on casts -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cast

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
variable {c : Foil l F} {b q : ℝ} (a : Cast c W ct b)
    {z : World.Dial S F σ} {p' : World.Display C σ X}
    {v : Vec d F.K} {n : Node d F.K}

private lemma noise (x : l.raw.R ⟶ F.ring) (h : x l.raw.t = c.t) (i : Fin d) :
    ‖(l.relay.sprig x).y i - l.notes x i‖ ≤ ‖c.t‖ := by
  rw [← h]
  let j : l.raw.R →+* unitBall F.K := x.hom.toRingHom
  change ‖j (l.raw.S i + l.raw.t * l.relay.z i) - j (l.raw.S i)‖ ≤ ‖j l.raw.t‖
  rw [map_add,map_mul,add_sub_cancel_left]
  exact (norm_mul_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) (x _ : unitBall F.K).property)

variable {a} {g : C.Framed} {w : F.Vec σ}

lemma Illuminates.read (hn : c.deck.Has n) (h : a.Illuminates (a.dial n) g w)
    (e : ℓ ∈ l.root.event r) :
    c.Reads ct ℓ c.bright n.y g w := by
  rw [h.iff hn.1 le_rfl]
  obtain ⟨x,hx,rfl⟩ := a.shines.lift n hn
  refine ⟨x,(a.hosts h.good e _).mpr ⟨hx.1,hx.2.1,hx.2.2.1,a.shines.zoom hx hn _⟩,
    fun i => (noise (c:=c) x hx.2.1 i).trans_lt ?_,a.shines.bright x hx hn⟩
  exact a.tall hn.1 i

lemma Illuminates.scan (h : a.Illuminates z g w) (hv : InShell c.deck.Ω v)
    (r : c.Reads ct ℓ c.dim v g w) :
    ∃ n, c.deck.Has n ∧ a.dial n = z ∧ Lead v n.y := by
  obtain ⟨x,hx,m,L⟩ := (h.iff hv a.dim).mp r
  obtain ⟨b,t,d,e⟩ := (a.hosts h.good r.event _).mp hx
  have l : Lead v (l.relay.sprig x).y := m.trans fun i => by
    rw [norm_sub_rev,← m.norm]
    exact (noise (c:=c) x t i).trans_lt (a.tall hv i)
  have o : c.Open x := ⟨b,t,d,l.mem hv⟩
  have has := a.shines.dim x o L
  exact ⟨_,has,(a.shines.zoom o has _).trans e.symm,l⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cast
