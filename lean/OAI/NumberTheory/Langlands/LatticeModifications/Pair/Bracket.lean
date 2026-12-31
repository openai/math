module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Glow
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Arch and bond criterion from album primitives

These tools let us specify a naked viewer change at matched atoms to
derive the complete arch data.

Especially useful where viewers are chosen by the geometry, and when
we cannot engineer a gate to be an equivalence on all naked personal
world-arrow spaces beforehand.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open ActionA

variable {S E : Ac.{0}} [Tensor S] {F : AF S E} {A : Active F}
  {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {C D : TriCat.{0}} {I J : Type*}
  {u : Album F C I} {v : Album F D J}

theorem clean_passive {X Y : S} (f : Mor X Y) :
    GlowClean d r (F.map f) := by
  intro p
  rw [Active.Commute, A.wr_passive]
  exact (A.wl_natural ..).symm

/-- Same shift hypothesis as `Arch.Good`. -/
def Shifter (f : AF C.ac D.ac) : Prop :=
  ∀ X j, Nonempty
    (IsoA (f (C.pack (C.shift X j))) (D.pack (D.shift (D.unpack (f (C.pack X))) j)))

structure Deal.Coupling [Abel S] [Measured S] {x : Hall S} {y : Hall S} {z : Hall S} {M : Type}
    (u : Deal x y M) (v : Deal z y M) (a : Arch x.toHouse z.toHouse) : Prop where
  good : a.Good
  holds (j) : a.Holds u v j
  view (j) : ∃ i, ∃ c : a.Square (x.atom i) (z.atom j),
    (∀ k, u.mass i k = v.mass j k) ∧ ∀ k ω, a.Match c (u.ker i k ω) (v.ker j k ω)

namespace Album.SetUp

variable [Abel S] [Measured S] [Abel E] [Measured E]
  {y : ActionA E S} {z : (regular S).ModData y F}
  (m : u.SetUp z d r) (n : v.SetUp z d r)
  {a : Matinee u.seed v.seed}

/-- Firm viewer changes suffice. Choose the pick and passive
wire isomorphism for each atom. -/
theorem firm (shift : Shifter a.play) (pick : J → I)
    (wire : ∀ j, IsoA (v.wire j) (u.wire (pick j)))
    (move : ∀ j, u.Glows v a (pick j) j (F.iso (wire j).symm)) :
    ∃ arch : Arch m.hall.toHouse n.hall.toHouse, arch.send = a.play ∧
      ∃ c, (⟨arch,pick,wire,c⟩ : Bond m.hall n.hall).Good := by
  obtain ⟨t⟩ := m.encore n fun j => ⟨_,_,move j, clean_passive _⟩
  choose c hc using fun j =>
    t.chart m.shared.peel (m.illuminated n (move j)) m.shared.bank m.shared.gen
  refine ⟨t.arch _,rfl,c,⟨AF.scales_id _,shift⟩, fun j B U => ?_⟩
  change (t.arch m.shared.peel).Match (c j) U (((wire j).hom ▷ₐ B).pull U)
  erw [Arch.Match, hc]
  change (AF.id E).sub (F.sub U) =
    (A.wr (F.map (wire j).inv) B).pull (F.sub (((wire j).hom ▷ₐ B).pull U))
  erw [AF.id_sub, A.wr_passive, m.shared.scale.exact.sub_pull, ← Mor.seq_pull,
    ← F.map_seq, ← wr_seq, (wire j).inv_hom]
  change F.sub U = (((tRight B).seq F).map (aid _)).pull _
  erw [AF.map_aid]
  exact (Mor.aid_pull _).symm

variable {q : Hall S} {M : Type}

/-- Active kernel comparison suffices naked, for each requested
target atom. -/
theorem diffuse {d₁ : Deal m.hall q M} {d₂ : Deal n.hall q M}
    (shift : Shifter a.play)
    (moves : ∀ j, ∃ i δ, u.Glows v a i j δ ∧ GlowClean d r δ.hom ∧
      (∀ k, d₁.mass i k = d₂.mass j k) ∧
      ∀ k ω, F.sub (d₁.ker i k ω) =
        (A.wr δ.hom (q.wire k)).pull (F.sub (d₂.ker j k ω))) :
    ∃ arch : Arch m.hall.toHouse n.hall.toHouse, arch.send = a.play ∧
      Deal.Coupling d₁ d₂ arch := by
  choose i δ g h μ p using moves
  obtain ⟨t⟩ := m.encore n fun j => ⟨_,_,g j,h j⟩
  refine ⟨t.arch _,rfl,⟨AF.scales_id _,shift⟩, ?_, ?_⟩
  · exact fun j => t.holds (m.illuminated n (g j)) m.shared.bank m.shared.gen
      m.shared.scale.exact (p j)
  · intro j
    obtain ⟨c,hc⟩ := t.chart m.shared.peel (m.illuminated n (g j)) m.shared.bank m.shared.gen
    refine ⟨_,c,μ j,fun k ω => ?_⟩
    rw [Arch.Match, hc]
    exact (AF.id_sub _).trans (p j k ω)

lemma plays {ι : Type} [Finite ι] {dims : ι → ℕ} [LengthComplete E]
    {p : Panel dims} {b : Budget}
    (rooms : u.Rooms p b) (shift : LinearShift C) :
    m.hall.Plays :=
  ⟨m.adapted.good, ‹LengthComplete E›, m.adapted.batch.good, m.covers rooms, shift⟩

end Album.SetUp

namespace Deal

universe ν
variable [Abel S] [Measured S] {x y z : Hall.{ν} S} {M : Type}

variable [GeneralizedBooleanAlgebra M] {bank : Bank S}

lemma Coupling.properties {u : Deal x y M} {v : Deal z y M} {a : Arch x.toHouse z.toHouse}
    (t : Coupling u v a) (hu : u.Plays bank) (hz : z.Plays) :
    v.Proper ∧ v.Lifts := by
  have l := hu.left.good.scale
  have r := hz.good.scale
  refine ⟨⟨fun j k => ?_, fun j k α β => ?_⟩, fun k Ω => ?_⟩
  · obtain ⟨i,c,_,m⟩ := t.view j
    apply r.faithful_one.sub_injective
    rw [← (a.chart c _).hom_epic.push_pull (z.real.sub (v.ker j k ⊥)), ← m k ⊥, hu.valid.bot,
      AF.sub_top, AF.sub_top, AF.sub_top]
    rw [← (a.chart c _).hom.pull_top, (a.chart c _).hom_epic.push_pull]
  · obtain ⟨i,c,_,m⟩ := t.view j
    apply r.faithful_one.sub_injective
    rw [← (a.chart c _).hom_epic.push_pull (z.real.sub (v.ker j k (α ⊔ β))), ← m k, hu.valid.sup,
      l.exact.sub_inf, t.good.scale.exact.sub_inf, m k, m k, ← Mor.pull_inf,
      (a.chart c _).hom_epic.push_pull, r.exact.sub_inf]
  · obtain ⟨_,h⟩ := hu.valid.lifts k Ω
    refine ⟨_, Arch.offered t.good hu.left.complete h fun j => ?_⟩
    obtain ⟨i,c,μ,m⟩ := t.view j
    exact ⟨_,c,μ k,m k⟩

variable [TensorMeasured S] [ValueAPI.{max ν 1,max ν 1}]
  [PlotAPI.{max ν 1,max ν 1,max ν 1}]

/-- Cross bracket. The old deal can move forward on the left slot and
the new one backward on the right slot to a common middle deal
thought of as a formal ledger with no prior proof of validity, only
a credit requirement (rectangular approximation). -/
theorem bracket {w : Hall.{ν} S} {u : Deal x y M} {v : Deal z w M} {bridge : Deal z y M}
    {a : Arch x.toHouse z.toHouse} {b : Arch w.toHouse y.toHouse}
    {χ : x.cat → ℂ} {ψ : y.cat → ℂ} {β : z.cat → ℂ} {γ : w.cat → ℂ}
    (hu : u.Plays bank) (hv : v.Plays bank)
    (qx : Lit bank x χ) (qy : Lit bank y ψ) (qz : Lit bank z β) (qw : Lit bank w γ)
    (l : Coupling u bridge a) (r : Coupling v.swap bridge.swap b)
    (credit : ∀ i j ω, bank (bridge.ker i j ω) 0)
    (left : χ = β ∘ a.obj) (right : γ = ψ ∘ b.obj) (Ω) :
    u.color bank Ω χ ψ = v.color bank Ω β γ := by
  obtain ⟨p,ll⟩ := l.properties hu hv.left
  obtain ⟨-,rr⟩ := r.properties hv.swap hu.right
  have mid : bridge.Plays bank :=
    ⟨hv.left,hu.right,hu.closed,p,ll,rr,credit⟩
  exact (under hu mid qx qy qz l.good l.holds left Ω).trans
    (underRight hv mid qz qw qy r.good r.holds right Ω).symm

end Deal
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
