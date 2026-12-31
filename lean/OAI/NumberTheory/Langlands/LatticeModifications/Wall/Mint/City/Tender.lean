module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Wallet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Voucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Binder
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-! # These bound scripts are priced -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City.{u} S σ T} [C.Flourishes] {i j : C.Site}

open Lab Filter

abbrev Basic (i : C.Site) := (pocket True i : Set (i.Q.ι → ℝ))

abbrev tender (i : C.Site) := {d | Tender i d}

abbrev Bound (i : C.Site) (s : i.Q.desk.Script) (n : ℕ) :=
  i.Q.desk.Binder s n (tender i) (Basic i)

lemma Bound.pull {s n d} (h : Bound i s n d) (f : C.Road i j) :
    Bound j (f.script s) n (f.depth d) :=
  Desk.Binder.pull h f.hom (q:=tender j) (W:=Basic j)
    (fun _ t => f.tender t) (fun _ x => f.pocket_pays x)

lemma Bound.priced {s n} (h : Bound i s n i.Q.desk.top) (u : i.Q.desk.Sound s) :
    Priced i.Q s n := by
  let P y := {d | i.Q.dir.cone.Le (i.Q.desk.v d) (i.Q.dir.old.vec y)}
  let F y := {x | i.Q.dir.cone.Fits x (i.Q.dir.old.vec y)}
  have a (d) (t : Tender i d) : ∀ᶠ y in atTop, d ∈ P y := by
    obtain ⟨w,_,z⟩ := t
    refine (eventually_ge_atTop w).mono fun y e => Le.trans
      (y:=i.Q.dir.old.vec w) ?_ (i.healthy.valid.safe.le (orthant_le.mpr e))
    rw [dir_old_vec]
    exact i.healthy.nn.mpr z
  have b (x) (t : x ∈ Basic i) : ∀ᶠ y in atTop, x ∈ F y := by
    rw [Basic,pocket,ite_eq_left trivial,← dir_old_vec] at t
    obtain ⟨v,rfl⟩ := t
    filter_upwards [eventually_ge_atTop v, eventually_ge_atTop (-v)] with y p q
    exact i.healthy.valid.safe.fits ⟨orthant_le.mpr p, orthant_le.mpr q⟩
  obtain ⟨y,m,r⟩ := ((eventually_ge_atTop 0).and (h.stable a b)).exists
  have g := orthant_nn.mpr m
  obtain ⟨k,l,c⟩ := r.budget u
  exact ⟨⟨n,k,l⟩,rfl,1,y,g,u,one_pos,i.healthy.valid.safe.nn g,_,_,c,
    fun _ h => by rw [one_smul]; exact h, fun _ h => by rw [one_smul]; exact h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
