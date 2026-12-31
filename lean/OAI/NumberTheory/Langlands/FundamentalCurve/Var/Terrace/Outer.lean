module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Terrace.Window
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Session.Twin.Local
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Vault.Solid

/-!
Opposite triangle sensing in the outer room
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter Topology Glaze
open Matrix

variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}
  {Q : Vault D L} {g : Gallery L}

namespace Terrace
variable (P : Terrace Q g V)
variable {m n : Machine L.P} {w v : Ctx Noise} {E F : Clear U R}

variable [U.CI] [OnClock D] [NozzleAPI] [ChargeTensorAPI]
  [PriceTheorem] [SurfaceTheorem] [T2Space G] [CompactSpace G]
  {x : M.Probe w.pos} {φ ψ : P.Grade w E}
  {d d' : w.pos → Dial M (Σ _ : J, I) G}

lemma bounce
    (hd : ∀ i, (d i).Reads (last V U) Q.π (x i))
    (hd' : ∀ i, (d' i).Reads (last V U) Q.π (x i))
    (ho : ∀ i, (d i).Opp (d' i)) (hx : x ≠ 0)
    (hφ : P.bench.Scores d φ) (hψ : P.bench.Scores d' ψ)
    {z} (hz : P.rack.IsClear (w := w) (E := E) z) :
    (P.room w E).Bounce φ ψ z := by
  have : Nonempty w.pos := by
    by_contra! h
    exact hx (funext fun i => isEmptyElim i)
  obtain ⟨Z,rfl⟩ := (P.clear_iff _).mp hz
  intro t K₀ hk r hr ε he
  obtain ⟨m,b,K,hK,rfl⟩ := Parlor.bill hk
  let J₀ := K.refMap ((P.room w E).view b)
  let F (φ : P.Grade w E) (d : w.pos → Dial M _ G) (j : J) :=
    hm φ t J₀ + hm φ (t-r) J₀ + r * rk (Z j) -
      2 * buy (P.morning w E d j) t
        ((r, Z j)::K.refMap (((P.S j).pack w E).read b))
  have lim {φ : P.Grade w E} {d : w.pos → Dial M _ G}
      (hd : ∀ i, (d i).Reads (last V U) Q.π (x i)) (hφ : P.bench.Scores d φ) :
      Tendsto (F φ d) V.f (𝓝 (flash φ t J₀ r ((P.emblazon w E).paint Z))) := by
    refine (tendsto_const_nhds.add (((P.emblazon w E).tendsto_paint Z).const_mul _)).sub
      (tendsto_const_nhds.mul ?_)
    have l := P.tendsto_score hd hφ
      ((r,Z)::K.refMap (fun T j => ((P.S j).pack w E).read b T)) id t
    simp only [CutTilt.refMap_cons, ← CutTilt.refMap_comp] at l
    exact l
  obtain ⟨j,air,l⟩ := ((P.air b).and (((lim hd hφ).add (lim hd' hψ)).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ he)))).exists
  let q := Dial.side true ∘ Dial.row j ∘ d
  let p := Dial.side false ∘ Dial.row j ∘ d'
  have step (i) :
      p i ≠ q i ∧ ((Dial.row j ∘ d) i).Reads U Q.π (x i) ∧
        ((Dial.row j ∘ d') i).Reads U Q.π (x i) := by
    have h1 := hd i; have h2 := hd' i; have h3 := ho i
    simp only [p,q, Function.comp_apply]
    generalize d i = α, d' i = β at *
    cases h3 <;> exact ⟨by simp [Dial.side,Dial.row],h1,h2⟩
  obtain ⟨v,hv,cv,_⟩ := (P.S j).launch true (fun i => (step i).2.1) E
  obtain ⟨u,hu,cu,h⟩ := (P.S j).launch false (fun i => (step i).2.2) E
  have live : Q.H.live u = true := by
    by_contra! a
    refine hx (funext fun i => ?_)
    have k := (step i).2.2
    rw [h (by simpa using a) i] at k
    exact k
  let T := (P.S j).twin w
  have se := T.sees p (air.trans (T.open_subset p))
  let B := (P.S j).pack w E
  obtain ⟨y,c,a⟩ := T.triangle (P := P.room w E) Q.regulated b air p q (fun i => (step i).1)
    u v live cu cv (P.licensed ⟨d,hd,hφ⟩) (P.licensed ⟨d',hd',hψ⟩) t K hK r hr
    (B.load.push (Z j)) ((B.load.push_mono le_top).trans
      ((B.load.push_top).trans B.range).le) se
  refine ⟨y,c,le_trans ?_ l.le⟩
  have read : B.load.pull ∘ (fun T => T _ se.showing) = B.read b :=
    funext fun T => (B.read_eq se T).symm
  have rank : rk (B.load.push (Z j)) = rk (Z j) := (len _).sb_push_monic B.monic _
  erw [hv.bid, hu.bid, CutTilt.refMap_cons, B.monic.pull_push, ← CutTilt.refMap_comp, read,
    rank] at a
  exact a

end Terrace
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
