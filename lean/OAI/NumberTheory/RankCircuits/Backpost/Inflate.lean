/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Backpost.Tube

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena

open NSA

set_option synthInstance.maxSize 4096

variable {g : Scale} {A B : Arena g} {V : A.Obj} {W : B.Obj}

namespace Track

def inflate (t : Track V W) (a : g.R) (p : 0 < a) : Track V W where
  Ticket x y b := ∃ c, t.Ticket x y c ∧ b = a*c
  nonneg := by rintro _ _ _ ⟨c,h,rfl⟩; exact mul_nonneg p.le h.nonneg
  zero := ⟨_,t.zero,(mul_zero _).symm⟩
  shift := by rintro _ _ _ ⟨_,h,rfl⟩ r; exact ⟨_,h.shift r,rfl⟩
  add := by
    rintro _ _ _ _ _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
    obtain ⟨c,j,u⟩ := t.add h k
    exact ⟨_,⟨_,j,rfl⟩,by cash⟩
  scale := by
    rintro _ _ _ ⟨_,h,rfl⟩ r v
    exact ⟨_,h.scale v.le,mul_left_comm ..⟩
  sort := by
    rintro _ _ _ _ _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
    obtain ⟨c,b,j,l,u⟩ := t.sort h k
    exact ⟨_,_,⟨_,j,rfl⟩,⟨_,l,rfl⟩,by cash⟩
  owe_zero := by rintro _ _ _ _ _ _ ⟨_,h,_⟩ ⟨_,k,_⟩; exact t.owe_zero h k

theorem Best.inflate {t : Track V W} {x u y c} {a : g.R} (p : 0 < a)
    (h : t.Best (a⁻¹ • x) u y c) :
    (t.inflate a p).Best x (a • u) (a • y) (a*(a*c)) where
  ticket := ⟨_,h.ticket.scale p.le,rfl⟩
  le := by
    rintro v z _ ⟨e,k,rfl⟩
    have e₁ : a • a⁻¹ • x = x := by flat x; rw [max_eq_left p.le,max_eq_left (inv_nonneg.mpr p.le),mul_inv_cancel_left₀ p.ne']
    have e₂ : a • a⁻¹ • v = v := by flat v; rw [max_eq_left p.le,max_eq_left (inv_nonneg.mpr p.le),mul_inv_cancel_left₀ p.ne']
    have b := mul_le_mul_of_nonneg_left
      (h.le (k.scale (inv_nonneg.mpr p.le))) (sq_nonneg a)
    rw [← e₁, ← e₂, Pt.d_smul, Pt.d_smul, max_eq_left p.le]
    cash

end Track

namespace Tube

theorem runs_inflate {I : NSA.Obj} {v : I → A.Obj} {w : I → B.Obj}
    (t : ∀ i, Tube (v i) (w i)) (a : I → g.R) (p : ∀ i, 0 < a i) (x : ∀ i, (v i).Pt)
    (lv : Legal v) (lw : Legal w) (lt : Legal t) (la : Legal a) (lx : Legal x) :
    Track.Runs (fun i => (t i).toTrack.inflate (a i) (p i)) x := by
  let z i := Scale.invNZ (a i) (p i).ne' • x i
  have lz : Legal z := by unfold z; legal
  exact ⟨fun i => a i • (t i).envelope.P (z i),fun i => a i • (t i).ship (z i),
    fun i => a i*(a i*(t i).envelope.rent (z i)),
    by legal,by legal,by legal,fun i => Track.Best.inflate (p i) ((t i).best _)⟩

theorem pays_inflate {I : NSA.Obj.{3}} {v : I → A.Obj} {w : I → B.Obj}
    (t : ∀ i, Tube (v i) (w i)) (a : I → g.R) (p : ∀ i, 0 < a i) (x : ∀ i, (v i).Pt)
    (hx : Richly x) (lw : Petit w := by rich) (lt : Petit t := by rich) (la : Petit a := by rich) :
    Track.Pays (fun i => (t i).toTrack.inflate (a i) (p i)) x := by
  have lv := Pt.petit_ambient hx
  let z i := Scale.invNZ (a i) (p i).ne' • x i
  intro u y c h
  have e i : c i + (u i).d (x i)^2/2 = a i ^ 2 * (t i).envelope.D (z i) := by
    have b : a i • z i = x i := by
      change a i • ((a i)⁻¹ • x i) = x i
      flat (x i)
      rw [max_eq_left (p i).le,max_eq_left (inv_nonneg.mpr (p i).le),mul_inv_cancel_left₀ (p i).ne']
    have r := (h i).unique (.inflate (p i) ((t i).best (z i)))
    rw [r.2.2,r.1,← b,Pt.d_smul,max_eq_left (p i).le,Envelope.D_eq]; ring
  simp only [e]
  rich

def inflate (t : Tube V W) (a : g.R) (p : 0 < a) : Tube V W where
  toTrack := t.toTrack.inflate a p
  forward _ x lx :=
    runs_inflate (fun _ => t) (fun _ => a) (fun _ => p) x
      (by legal) (by legal) (by legal) (by legal) lx
  backward _ y ly :=
    runs_inflate (fun _ => t.symm) (fun _ => a) (fun _ => p) y
      (by legal) (by legal) (by legal) (by legal) ly
  pays _ x hx := pays_inflate (fun _ => t) (fun _ => a) (fun _ => p) x hx
  pays' _ x hx := pays_inflate (fun _ => t.symm) (fun _ => a) (fun _ => p) x hx

@[legal] theorem legal_inflate : Legal (@inflate _ A B) := by
  legal_intro I v lv w lw t lt a la p lp
  apply plot
  · intro J r x lx
    exact runs_inflate (fun j => t (r j)) (fun j => a (r j)) (fun j => p (r j)) x
      (by legal) (by legal) (by legal) (by legal) lx
  · intro J r y ly
    exact runs_inflate (fun j => (t (r j)).symm) (fun j => a (r j)) (fun j => p (r j)) y
      (by legal) (by legal) (by legal) (by legal) ly
  · intro _ r x hx
    exact pays_inflate (fun j => t (r j)) (fun j => a (r j)) (fun j => p (r j)) x hx
  · intro _ r x hx
    exact pays_inflate (fun j => (t (r j)).symm) (fun j => a (r j)) (fun j => p (r j)) x hx

theorem inflate_ticket (t : Tube V W) {a} (p : 0 < a) {x y c} (h : t.Ticket x y c) :
    (t.inflate a p).Ticket x y (a*c) := ⟨_,h,rfl⟩

theorem inflate_Link (t : Tube V W) {a} (p : 0 < a) {x y} :
    (t.inflate a p).Link x y ↔ t.Link x y := by
  constructor
  · rintro ⟨c,h,e⟩
    have : c = 0 := by cash
    subst c; exact h
  · intro h
    simpa using t.inflate_ticket p h

end Tube
end OAI.NumberTheory.RankCircuits.Arena
