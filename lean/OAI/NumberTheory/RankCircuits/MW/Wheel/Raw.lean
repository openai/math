/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Palette.Shop

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Cabinet Assembly
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S}

namespace Stage
variable {z : Station} (S : Stage z)

/-- Macroscopic recovery in raw invoice units. -/
def Lease (c : ℝˢ) (F : S.V.Flag) (h : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ G : S.V.Flag, G.box c ∧ Capped (G.nd F) ε ∧ Capped (S.invoice G) (h+ε)

/-- Macroscopic Moreau lower bound, allowing all boxes through Stage precision. -/
def Moreau (F : S.V.Flag) (w h : ℝ) :=
  ∀ c, S.r.Mod c → ∀ G : S.V.Flag, G.box c →
    up h ≤ₐ[2] S.invoice G + up w * G.nd F ^ 2

theorem lease {c} {F : S.V.Flag} (b : F.box c) {h} (p : Capped (S.invoice F) h) :
    S.Lease c F h :=
  fun _ e => ⟨F,b,by simpa [Flag.nd] using Capped.zero.mono e.le,p.mono (by linarith)⟩
end Stage

namespace Basin
variable {B : Basin R} {X : B.Pt} {u : C.Line} {h w : ℝ}

theorem carry_nd (u : C.Line) (F G : S.V.Flag) :
    (carry S u F).nd (carry S u G) = F.nd G := by
  have s := carry_sq (S:=S) u F G
  rw [S.sd,S.sd] at s
  cash only [s]

theorem price_of_lease (l : S.Lease B.c (carry S u X.flag) (B.rate*h)) :
    Price u X h := by
  apply (B.epi _).closed; intro ε e
  obtain ⟨F,f,d,p⟩ := l (min (ε/2) (B.rate*(ε/2))) (by cash only [B.pos,e])
  obtain ⟨Y,rfl⟩ := pull X (u:=u) f (by rw [S.sd]; trop only [d])
  rw [carry_nd] at d
  refine ⟨Y,h+ε/2,Paid.price ?_,?_,by linarith⟩
  · exact (p.down (through (S.height_le f B.mod))).mono (by rw [mul_add]; gcongr; exact min_le_right ..)
  · rw [dist_comm]; exact lt_of_le_of_lt (d.back (Y.nd X)) (by cash only [e])

theorem Price.lease (p : Price u X h) : S.Lease B.c (carry S u X.flag) (B.rate*h) := by
  obtain ⟨Y,d,b⟩ := p
  have y : (carry S u Y.flag).box B.c := Flag.Within.move _ Y.box
  obtain ⟨Z,z,p,j⟩ := S.recover_near y B.nn B.mod
    (by trop -triggers only [b.mod]) (v:=S.D.r) (by trop) (by rtrop)
  intro ε e
  refine ⟨Z,z,Capped.mono ?_ e.le,(Capped.down b (through p)).mono (by linarith)⟩
  have n : Palette.Fog R Z (carry S u Y.flag) := by rw [Palette.Fog,Flag.d₁_comm]; rtrop only [j]
  have s := n.sd B.cap z y; rw [S.sd] at s
  have k : (carry S u Y.flag).nd (carry S u X.flag) ≺ 1 := by
    rw [carry_nd]
    have g := Y.nd X
    rw [dist_comm,d,HasSt,EmbedStd.zero] at g
    trop -triggers only [g]
  rw [Capped,EmbedStd.zero]
  trop only [s,k,Arena.Pt.d_triangle Z.unitPt (carry S u Y.flag).unitPt (carry S u X.flag).unitPt]

private theorem moreau_height (pos : 0 < w)
    (l : ∀ Y k, Price u Y k → h ≤ B.rate*k + w*dist Y X ^ 2)
    {F : S.V.Flag} (b : F.box B.c) :
    up h ≤ₐ[2] S.height F + up w * sqDist F (carry S u X.flag) := by
  rcases le_or_gt (up h) (S.height F + up w * sqDist F (carry S u X.flag)) with ok|cheap
  · exact .of_le ok
  have pos' : 0 < (up w : C.G.R) := up_pos pos
  obtain ⟨Y,rfl⟩ := pull X (u:=u) b (by
    rw [S.sd] at cheap ⊢
    trop only [S.height_nn F,pos',cheap])
  rw [carry_sq] at cheap ⊢
  obtain ⟨k,p⟩ := B.sell (x:=S.height (carry S u Y.flag)) (by
    rw [S.sd] at cheap; trop only [S.height_nn (carry S u Y.flag),pos',cheap])
  exact ((HasSt.of_up _).le (p.add ((HasSt.of_up _).mul (Y.sd X)))).mp
    (l Y k (Paid.price (.st p)))

theorem moreau (pos : 0 < w)
    (l : ∀ Y k, Price u Y k → h ≤ B.rate*k + w*dist Y X ^ 2) :
    S.Moreau (carry S u X.flag) w h := by
  intro c m F f
  have g : C.G.Mod B.c := by trop only [B.mod]
  rw [← S.sd]
  refine (moreau_height pos l (F:=F.clip _ g) (Flag.clip_box B.nn)).trans
    (AlmostLE.add ?_ (.of_le ?_))
  · exact (AlmostLE.of_le (S.levy.clamp F ..)).trans (through (S.height_le f m))
  · exact mul_le_mul_of_nonneg_left (sqDist_clamp F _ (Flag.Within.move _ X.box)) (up_nn pos.le)
