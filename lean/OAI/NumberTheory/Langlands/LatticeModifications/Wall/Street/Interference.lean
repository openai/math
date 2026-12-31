module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Alignment
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Network

/-!
# Aligned frequencies always agree (on shared domain)
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic
variable {A B : R.Alg}
  {O : Layer S} {T : Trait S} {M : Model O T} {c : S.Center}
  {u : EStamp M.gd} {x : M.space A} {d : Dock R.p A} {k : ℕ}

variable {D : Setting R} {r : Reading D O} {aim : D.Stone → R.JAll}
variable {P : Layer S} {N : Model P T} {v : EStamp N.gd} (a : M.Map N)

section
variable [ChartedAPI R.k] {s : Reading D P} (reads : a.layer.Reads r s)
    {ρ : Radio c M u k} {σ : Radio c N v k}
    (hm : Charted M.special.space) (hn : Charted N.special.space)
    (hρ : Aligned ρ r aim) (hσ : Aligned σ s aim)
    (lit : Lit r (scan M u))

include reads hm hn hρ hσ lit
lemma send_interference [PerfectRing A R.p] {y : N.space A}
    (e : a.map.app x = y) (hx hy) :
    ρ.send x hx = σ.send y hy := by
  obtain ⟨X,rfl⟩ := join_pool ρ.medium.cap _ hx
  obtain ⟨Y,rfl⟩ := join_pool σ.medium.cap _ hy
  have he : a.special.map.app X.val = Y.val :=
    spIncl_inj ((congrArg (fun f => Space.Hom.app f X.val) a.comm).trans e)
  obtain ⟨g,hg,sg⟩ := hρ
  obtain ⟨g',hg',sg'⟩ := hσ
  let l := (pool M u).ι ≫ a.special.map
  let r' := (pool N v).ι
  let W := pb l r'
  have hw : Charted W := (charted_pool hm).pb (charted_pool hn) hn _ _
  have h : pb.fst l r' ≫ g = pb.snd l r' ≫ g' := by
    refine (hg.pull _).unique ?_ hw (lit.pull _)
    intro z b d w e
    apply hg' _ _ _ w
    rw [←reads, e]
    change a.layer.sp.app (M.special.map.app _) = N.special.map.app _
    have h := congrArg (fun f => Space.Hom.app f z.val.1.val) a.special.over
    exact h.symm.trans (congrArg N.special.map.app z.prop)
  let z : W A := ⟨(X,Y),he⟩
  exact (sg X).symm.trans ((congrArg (fun f => Space.Hom.app f z) h).trans (sg' Y))

lemma interference {C : Clip.Tank R} {r : A} {ψ : WittVector R.p A →+* C}
    (hp : M.param.val x = N.param.val (a.map.app x))
    (q : Listening c M u x r ψ) (q' : Listening c N v (a.map.app x) r ψ) :
    ρ.through.point q = σ.through.point q' := by
  obtain ⟨y,hy⟩ := ρ.medium.sound x
  exact ρ.same σ q q' hp hy (hy.down a) fun f _ =>
    send_interference a reads hm hn hρ hσ lit (a.map.naturality f x)

end
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
