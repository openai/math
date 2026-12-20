module
-- OAI.NumberTheory.EllipticRank: extracted from Hearth.Rebox for exact laws with sparse actors.
public import OAI.NumberTheory.RankCircuits.Archive.Actor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Igneous.Rack
open EC

/-- Row renaming preserving levels. -/
structure Route (r : Rack) where
  g : Equiv.Perm r.Row
  level (i) : (g i).1 = i.1

namespace Route
variable {r : Rack} {E : Env} (u : Route r) (j : Job E)

def inv : Route r := ⟨u.g⁻¹, fun i => by simpa using (u.level (u.g⁻¹ i)).symm⟩

def rebox (x : r.Letters j) : r.Letters j := fun i =>
  ⟨x (u.g⁻¹ i), by
    have e := (x (u.g⁻¹ i)).property
    rw [← u.inv.level i]
    exact e⟩

def inbox : Equiv.Perm (r.Letters j) where
  toFun := u.rebox j
  invFun := u.inv.rebox j
  left_inv := by
    intro x; funext i
    apply Subtype.ext
    change (x (u.g⁻¹ (u.g i))).val = _
    rw [show u.g⁻¹ (u.g i) = i by simp]
  right_inv := by
    intro x; funext i
    apply Subtype.ext
    change (x (u.g (u.g⁻¹ i))).val = _
    rw [show u.g (u.g⁻¹ i) = i by simp]

def pile : Equiv.Perm (r.Packet j) :=
  Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) (Equiv.prodCongr (u.inbox j) (.refl _)))

def index : Equiv.Perm (r.Registry j) :=
  Equiv.arrowCongr (Equiv.prodCongr u.g (.refl _)) (.refl _)

def router : Equiv.Perm (r.Actor j) :=
  Equiv.prodCongr (.refl _) (Equiv.prodCongr (u.index j) (hearPod (u.pile j)))

variable {j}

theorem router_apply (a : r.Actor j) :
    u.router j a = (a.1,u.index j a.2.1,hearPod (u.pile j) a.2.2) := rfl

theorem index_apply (z : r.Registry j) (i c) :
    u.index j z (i,c) = z (u.g⁻¹ i,c) := rfl

private theorem modulate_apply (z : r.Registry j) (t b i) :
    modulate t b z i =
    r.chop j i.1 (∑ c, signal t b c • z (i,c)) := rfl

private theorem inbox_add (x y : r.Letters j) :
    u.inbox j (x+y) = u.inbox j x + u.inbox j y := by
  funext; rfl

private theorem mod_conj (z : r.Registry j) (t b) :
    modulate t b (u.index j z) = u.inbox j (modulate t b z) := by
  funext i; apply Subtype.ext
  change _ = (modulate t b z (u.g⁻¹ i)).val
  rw [modulate_apply,modulate_apply]
  simp only [index_apply]
  rw [← u.inv.level i]
  rfl

theorem advance_conj (z : r.Registry j) (p : r.Packet j) :
    advance (u.index j z) (u.pile j p) = u.pile j (advance z p) := by
  obtain ⟨t,b,x,d,s⟩ := p
  change (t,b,u.inbox j x + modulate t b (u.index j z),d,s) =
    (t,b,u.inbox j (x + modulate t b z),d,s)
  rw [inbox_add,mod_conj]

theorem observe_router (a : r.Actor j) :
    observe (u.router j a).2 = hearPod (u.pile j) (observe a.2) := by
  have f : advance (u.index j a.2.1) * u.pile j = u.pile j * advance a.2.1 :=
    Equiv.ext (u.advance_conj _)
  simpa only [observe, router_apply, map_mul, Equiv.Perm.mul_apply] using
    DFunLike.congr_fun (congrArg hearPod f) a.2.2
theorem router_shift (x y : r.Stroke j) (h : ∀ b, u.index j (x b) = y b)
    (a : r.Actor j) :
    u.router j (actorShift x a) = actorShift y (u.router j a) := by
  simp only [actorShift_apply,router_apply]
  rw [← h]
  rfl

end Route
end Igneous.Rack
end OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.RankCircuits.Igneous
open EC NSA

namespace Rack

variable {r : Rack} {E : Env} {j : Job E}

/-- Small subgroup of packet recodings which get exact symmetry. -/
def Binned (p : Equiv.Perm (r.Packet j)) :=
  ∃ (u : Route r) (x : r.Registry j), p = advance x * u.pile j

namespace Route

instance : One (Route r) := ⟨⟨1, fun _ => rfl⟩⟩

theorem inbox_one : (1 : Route r).inbox j = 1 :=
  Equiv.ext fun _ => rfl

theorem pile_one : (1 : Route r).pile j = 1 :=
  Equiv.ext fun _ => rfl

instance : Mul (Route r) :=
  ⟨fun u v => ⟨u.g * v.g, fun i => (u.level _).trans (v.level i)⟩⟩

theorem pile_mul (u v : Route r) :
    (u * v).pile j = u.pile j * v.pile j :=
  Equiv.ext fun _ => rfl

end Route

theorem binned_advance (x : r.Registry j) : Binned (advance x) :=
  ⟨1, x, by rw [Route.pile_one, mul_one]⟩

theorem route_zero : advance (0 : r.Registry j) = 1 :=
  mul_left_cancel (by rw [← advance_add,zero_add,mul_one])

theorem binned_one : Binned (1 : Equiv.Perm (r.Packet j)) :=
  route_zero ▸ binned_advance (0 : r.Registry j)

theorem binned_pile (u : Route r) : Binned (u.pile j) :=
  ⟨u, 0, by rw [route_zero,one_mul]⟩

variable {p q : Equiv.Perm (r.Packet j)}

theorem Binned.mul : Binned p → Binned q → Binned (p*q) := by
  rintro ⟨u,x,rfl⟩ ⟨v,y,rfl⟩
  refine ⟨u * v, x + u.index j y, ?_⟩
  rw [Route.pile_mul,advance_add,mul_assoc,mul_assoc,← mul_assoc _ (u.pile j) (v.pile j),
    show advance (u.index j y) * u.pile j = u.pile j * advance y from Equiv.ext (u.advance_conj y),
    mul_assoc]

theorem Binned.inv (h : Binned p) : Binned p⁻¹ := by
  have e : p ^ (orderOf p - 1) = p⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← pow_succ,Nat.sub_add_cancel (orderOf_pos p), pow_orderOf_eq_one])
  rw [← e]
  generalize orderOf p - 1 = m
  induction m with
  | zero => rw [pow_zero]; exact binned_one
  | succ m ih => rw [pow_succ]; exact ih.mul h

end Rack

variable {E : Env}

@[internal] def Binned (p : HPerm (Packet E)) : Prop := ★(Rack.Binned p)

theorem binned_advance (x : Registry E) : Binned (advance x) := by
  standardize; exact Rack.binned_advance x

theorem binned_one : Binned (1 : HPerm (Packet E)) := by
  standardize; exact Rack.binned_one

end OAI.NumberTheory.RankCircuits.Igneous
