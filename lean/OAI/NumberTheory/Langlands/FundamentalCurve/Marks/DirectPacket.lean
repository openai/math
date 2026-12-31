module

public import OAI.NumberTheory.Langlands.PureRow
public import OAI.NumberTheory.Langlands.UnaryTest

/-!
# FC §70's packet convention

In a unary setup, packets agree with FC's convention with direct
fractional-ideal membership, only finite orbit-set deletions and one scalar
sequence of errors. This bridge does not change displayed arrays at all.
On powers we use multiplier orders as in P3.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open CategoryTheory Sites Forms HeckeLFunctions Lift Orders Filter TopologicalSpace
open scoped CompactlySupported

variable {k : Type} [Field k] [Points k] {G : Ground} [G.Places]
    {D : Display k} (M : Marks G.Pt D) (f : Deco.Family D)

abbrev layers : Setup D C_c(G.Pt, ℝ) := ⟨M.orders, f⟩

variable [(M.layers f).Good]

/-- The packet predicate following FC §70. The theta row condition says:
a finite rational combination of pairs (point square, theta contribution).
`b` is the principal contribution `prin u / N`. -/
structure DirectPacket (X : D.Test) (t : Compacts G.Pt) (p : C_c(G.Pt, ℝ))
    (x : ℕ → (M.layers f).SquarePt X) (y : (f.dec X).DSeq) : Prop where
  support : tsupport p ⊆ (t : Set G.Pt)
  places : ∃ s : Finset (Option Nat.Primes), (t : Set G.Pt) = ⋃ v ∈ s, G.place ⁻¹' {v}
  ok : (f.dec X).DOk y
  rows : ∃ d : C_c(G.Pt, ℝ), tsupport d ⊆ (t : Set G.Pt) ∧ (∀ z ∈ t, d z = 1) ∧ 0 ≤ d ∧
    ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε atTop (nhds 0) ∧
    ∀ i, ∃ a, ∃ (N : ℕ) (u : (M.orders.O t X)ˣ) (b : Trop k (M.orders.O t X)),
      (x i,a) ∈ Phi.thetaRows (f.dec X).Still.subtype ∧
      0 < N ∧ M.orders.Direct t X N p (ε i • d) u ∧ N • b = Trop.prin k u ∧
      y i = Trop.map ((f.dec X).inc ≫ (f.dec X).mer).hom a -
        Trop.map ((M.layers f).toMer t X).hom b

variable {M f} {X : D.Test} {s : Compacts G.Pt} {p : C_c(G.Pt, ℝ)}
    {x : ℕ → (M.layers f).SquarePt X} {y : (f.dec X).DSeq}

theorem DirectPacket.packet (D : M.DirectPacket f X s p x y) :
    (M.layers f).Packet X s p x y := by
  have : M.orders.Law := (Setup.Good.law (U := M.layers f))
  obtain ⟨d,hd,-,hd',ε,hε,tε,h⟩ := D.rows
  refine ⟨D.support,D.ok,d,hd',hd,ε,hε,tε, fun i => ?_⟩
  obtain ⟨a,N,u,b,ha,hN,hu,hb,e⟩ := h i
  exact Setup.row_theta.mpr ⟨a,b,ha,⟨N,hN,u,hu.test,hb⟩,e⟩

variable [G.OrbitRules]

theorem exists_direct (h : M.Fracs) (P : (M.layers f).Packet X s p x y) :
    ∃ t, s ≤ t ∧ M.DirectPacket f X t p x y := by
  have := h.orders_law
  obtain ⟨t,d,hst,T,hd,hd1,d0⟩ := G.orbit_enlargement s
  obtain ⟨r,-,-,ε,hε,tε,H⟩ := P.rows
  obtain ⟨C,hC,direct⟩ := h.direct_constant hst r hd hd1
  refine ⟨t,hst, fun _ hy => hst (P.fit hy),T,P.ok,d,hd,hd1,d0,fun i => ε i * C,
    fun i => mul_pos (hε i) hC, by simpa using tε.mul_const C, fun i => ?_⟩
  obtain ⟨a,b,ha,⟨N,hN,u,hu,hb⟩,e⟩ := Setup.row_theta.mp (H i)
  refine ⟨a,N,_,Trop.map (M.orders.res hst X).hom b,ha,hN,
    direct (by exact_mod_cast hN) (hε i) hu, ?_,?_⟩
  · rw [← map_nsmul, hb, Trop.map_prin]
  · rw [← Setup.trop_comp, (M.layers f).res_toMer]
    exact e

theorem gen_iff (h : M.Fracs) {z y'} :
    (M.layers f).Gen X z p y' ↔
      ∃ t x y, M.DirectPacket f X t p x y ∧
        (M.layers f).tensor X x = z ∧ (f.dec X).dsym y = y' := by
  constructor
  · rintro ⟨s,x,y,P,e,e'⟩
    obtain ⟨t,-,H⟩ := exists_direct h P
    exact ⟨_,_,_,H,e,e'⟩
  · rintro ⟨t,x,y,D,e,e'⟩
    exact ⟨_,_,_,D.packet,e,e'⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks
