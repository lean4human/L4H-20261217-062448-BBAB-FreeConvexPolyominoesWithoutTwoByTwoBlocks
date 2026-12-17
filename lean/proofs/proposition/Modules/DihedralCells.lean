import SquareSymmetry
import OrbitCodes

namespace PolyominoCount

open DihedralGroup SimpleGraph

private def rot (i : ZMod 4) (p : Cell37) : Cell37 :=
  match i.val with
  | 0 => p
  | 1 => (-p.2,p.1)
  | 2 => (-p.1,-p.2)
  | _ => (p.2,-p.1)

def symCell : DihedralGroup 4 → Cell37 → Cell37
  | r i => rot i
  | sr i => reflect37 ∘ rot i

private theorem rot_mul (g h : DihedralGroup 4) (p : Cell37) :
    symCell (g*h) p = symCell g (symCell h p) := by
  cases g <;> cases h <;> rename_i a b <;>
    simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;>
    fin_cases a <;> fin_cases b
  · change (p.1, p.2) = (p.1, p.2)
    first | rfl | simp
  · change (-(p.2), p.1) = (-(p.2), p.1)
    first | rfl | simp
  · change (-(p.1), -(p.2)) = (-(p.1), -(p.2))
    first | rfl | simp
  · change (p.2, -(p.1)) = (p.2, -(p.1))
    first | rfl | simp
  · change (-(p.2), p.1) = (-(p.2), p.1)
    first | rfl | simp
  · change (-(p.1), -(p.2)) = (-(p.1), -(p.2))
    first | rfl | simp
  · change (p.2, -(p.1)) = (-(-(p.2)), -(p.1))
    first | rfl | simp
  · change (p.1, p.2) = (-(-(p.1)), p.2)
    first | rfl | simp
  · change (-(p.1), -(p.2)) = (-(p.1), -(p.2))
    first | rfl | simp
  · change (p.2, -(p.1)) = (-(-(p.2)), -(p.1))
    first | rfl | simp
  · change (p.1, p.2) = (-(-(p.1)), -(-(p.2)))
    first | rfl | simp
  · change (-(p.2), p.1) = (-(p.2), -(-(p.1)))
    first | rfl | simp
  · change (p.2, -(p.1)) = (p.2, -(p.1))
    first | rfl | simp
  · change (p.1, p.2) = (p.1, -(-(p.2)))
    first | rfl | simp
  · change (-(p.2), p.1) = (-(p.2), -(-(p.1)))
    first | rfl | simp
  · change (-(p.1), -(p.2)) = (-(p.1), -(p.2))
    first | rfl | simp
  · change (-(p.1), p.2) = (-(p.1), p.2)
    first | rfl | simp
  · change (-(-(p.2)), p.1) = (-(-(p.2)), p.1)
    first | rfl | simp
  · change (-(-(p.1)), -(p.2)) = (-(-(p.1)), -(p.2))
    first | rfl | simp
  · change (-(p.2), -(p.1)) = (-(p.2), -(p.1))
    first | rfl | simp
  · change (-(p.2), -(p.1)) = (-(p.2), -(p.1))
    first | rfl | simp
  · change (-(p.1), p.2) = (-(p.1), -(-(p.2)))
    first | rfl | simp
  · change (-(-(p.2)), p.1) = (-(-(p.2)), -(-(p.1)))
    first | rfl | simp
  · change (-(-(p.1)), -(p.2)) = (-(-(p.1)), -(p.2))
    first | rfl | simp
  · change (-(-(p.1)), -(p.2)) = (-(-(p.1)), -(p.2))
    first | rfl | simp
  · change (-(p.2), -(p.1)) = (-(-(-(p.2))), -(p.1))
    first | rfl | simp
  · change (-(p.1), p.2) = (-(-(-(p.1))), -(-(p.2)))
    first | rfl | simp
  · change (-(-(p.2)), p.1) = (-(-(p.2)), -(-(p.1)))
    first | rfl | simp
  · change (-(-(p.2)), p.1) = (p.2, -(-(p.1)))
    first | rfl | simp
  · change (-(-(p.1)), -(p.2)) = (p.1, -(-(-(p.2))))
    first | rfl | simp
  · change (-(p.2), -(p.1)) = (-(p.2), -(-(-(p.1))))
    first | rfl | simp
  · change (-(p.1), p.2) = (-(p.1), -(-(p.2)))
    first | rfl | simp
  · change (-(p.1), p.2) = (-(p.1), p.2)
    first | rfl | simp
  · change (-(-(p.2)), p.1) = (-(-(p.2)), p.1)
    first | rfl | simp
  · change (-(-(p.1)), -(p.2)) = (-(-(p.1)), -(p.2))
    first | rfl | simp
  · change (-(p.2), -(p.1)) = (-(p.2), -(p.1))
    first | rfl | simp
  · change (-(-(p.2)), p.1) = (-(-(p.2)), p.1)
    first | rfl | simp
  · change (-(-(p.1)), -(p.2)) = (-(-(p.1)), -(p.2))
    first | rfl | simp
  · change (-(p.2), -(p.1)) = (-(-(-(p.2))), -(p.1))
    first | rfl | simp
  · change (-(p.1), p.2) = (-(-(-(p.1))), p.2)
    first | rfl | simp
  · change (-(-(p.1)), -(p.2)) = (-(-(p.1)), -(p.2))
    first | rfl | simp
  · change (-(p.2), -(p.1)) = (-(-(-(p.2))), -(p.1))
    first | rfl | simp
  · change (-(p.1), p.2) = (-(-(-(p.1))), -(-(p.2)))
    first | rfl | simp
  · change (-(-(p.2)), p.1) = (-(-(p.2)), -(-(p.1)))
    first | rfl | simp
  · change (-(p.2), -(p.1)) = (-(p.2), -(p.1))
    first | rfl | simp
  · change (-(p.1), p.2) = (-(p.1), -(-(p.2)))
    first | rfl | simp
  · change (-(-(p.2)), p.1) = (-(-(p.2)), -(-(p.1)))
    first | rfl | simp
  · change (-(-(p.1)), -(p.2)) = (-(-(p.1)), -(p.2))
    first | rfl | simp
  · change (p.1, p.2) = (-(-(p.1)), p.2)
    first | rfl | simp
  · change (-(p.2), p.1) = (-(-(-(p.2))), p.1)
    first | rfl | simp
  · change (-(p.1), -(p.2)) = (-(-(-(p.1))), -(p.2))
    first | rfl | simp
  · change (p.2, -(p.1)) = (-(-(p.2)), -(p.1))
    first | rfl | simp
  · change (p.2, -(p.1)) = (-(-(p.2)), -(p.1))
    first | rfl | simp
  · change (p.1, p.2) = (-(-(p.1)), -(-(p.2)))
    first | rfl | simp
  · change (-(p.2), p.1) = (-(-(-(p.2))), -(-(p.1)))
    first | rfl | simp
  · change (-(p.1), -(p.2)) = (-(-(-(p.1))), -(p.2))
    first | rfl | simp
  · change (-(p.1), -(p.2)) = (-(-(-(p.1))), -(p.2))
    first | rfl | simp
  · change (p.2, -(p.1)) = (-(-(-(-(p.2)))), -(p.1))
    first | rfl | simp
  · change (p.1, p.2) = (-(-(-(-(p.1)))), -(-(p.2)))
    first | rfl | simp
  · change (-(p.2), p.1) = (-(-(-(p.2))), -(-(p.1)))
    first | rfl | simp
  · change (-(p.2), p.1) = (-(p.2), -(-(p.1)))
    first | rfl | simp
  · change (-(p.1), -(p.2)) = (-(p.1), -(-(-(p.2))))
    first | rfl | simp
  · change (p.2, -(p.1)) = (-(-(p.2)), -(-(-(p.1))))
    first | rfl | simp
  · change (p.1, p.2) = (-(-(p.1)), -(-(p.2)))
    first | rfl | simp

instance : MulAction (DihedralGroup 4) Cell37 where
  smul := symCell
  one_smul _ := rfl
  mul_smul := rot_mul

end PolyominoCount

namespace PolyominoCount

open DihedralGroup SimpleGraph

private theorem sym_shift (g : DihedralGroup 4) (d p : Cell37) :
    symCell g (move37 d p) = move37 (symCell g d) (symCell g p) := by
  cases g <;> rename_i a <;> fin_cases a <;>
    dsimp [symCell, rot, reflect37, Function.comp_def, ZMod.val, move37] <;>
    ext <;> simp [add_comm]

private theorem sym_adj (g : DihedralGroup 4) (a b : Cell37) :
    latticeAdj (symCell g a) (symCell g b) ↔ latticeAdj a b := by
  cases g <;> rename_i i <;> fin_cases i <;>
    dsimp [symCell, rot, reflect37, Function.comp_def, ZMod.val] <;>
    simp only [latticeAdj] <;>
    constructor <;> intro adj <;>
    rcases adj with adj | adj | adj | adj <;> omega

def symShape (g : DihedralGroup 4) (s : Shape37) : Shape37 := s.image (symCell g)

private theorem sym_injective (g : DihedralGroup 4) : Function.Injective (symCell g) := by
  intro a b h
  change g • a = g • b at h
  calc
    a = g⁻¹ • (g • a) := (inv_smul_smul _ _).symm
    _ = g⁻¹ • (g • b) := by rw [h]
    _ = b := inv_smul_smul _ _

private theorem symShape_card (g : DihedralGroup 4) (s : Shape37) :
    (symShape g s).card = s.card := Finset.card_image_of_injective _ (sym_injective g)

private theorem symShape_mul (g h : DihedralGroup 4) (s : Shape37) :
    symShape (g*h) s = symShape g (symShape h s) := by
  unfold symShape
  rw [Finset.image_image]
  congr 1
  funext v
  exact rot_mul g h v

private theorem symShape_translate (g : DihedralGroup 4) (d : Cell37) (s : Shape37) :
    symShape g (translate37 d s) = translate37 (symCell g d) (symShape g s) := by
  unfold symShape translate37
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext v
  exact sym_shift g d v

private noncomputable def symShape_iso (g : DihedralGroup 4) (s : Shape37) :
    cellGraph s ≃g cellGraph (symShape g s) where
  toEquiv := Equiv.ofBijective (fun p => ⟨symCell g p.1, Finset.mem_image_of_mem _ p.2⟩) (by
    refine ⟨?_, ?_⟩
    · intro x y he
      apply Subtype.ext
      exact sym_injective g (congrArg Subtype.val he)
    · intro a
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp a.2
      exact ⟨⟨x,hx⟩, Subtype.ext he⟩)
  map_rel_iff' := sym_adj g _ _

end PolyominoCount

namespace PolyominoCount

open DihedralGroup SimpleGraph
open scoped Classical

private theorem tree_rot {s : Shape37} (hs : tree37 s) (i : ZMod 4) :
    tree37 (s.image (rot i)) := by
  fin_cases i
  · change tree37 (s.image id)
    simpa using hs
  · exact tree_turn hs
  · convert tree_turn (tree_turn hs) using 1
    simp only [R37, Finset.image_image]
    congr 1
  · convert tree_turn (tree_turn (tree_turn hs)) using 1
    simp only [R37, Finset.image_image]
    congr 1
    funext p
    ext <;> simp [rot, ZMod.val, turn37, Function.comp_def]

private theorem tree_symShape {s : Shape37} (hs : tree37 s) (g : DihedralGroup 4) :
    tree37 (symShape g s) := by
  cases g with
  | r i => exact tree_rot hs i
  | sr i =>
    change tree37 (s.image (reflect37 ∘ rot i))
    rw [← Finset.image_image]
    exact tree_reflect (tree_rot hs i)

noncomputable def eligibleShapes (k : ℕ) : Finset Shape37 := (fixed37 k).filter tree37

abbrev Eligible (k : ℕ) := ↥(eligibleShapes k)

private theorem normSym_mem {k : ℕ} (g : DihedralGroup 4) (s : Eligible k) :
    norm37 (symShape g s.1) ∈ eligibleShapes k := by
  obtain ⟨hcard,hconn,htree,_⟩ := (mem_eligible_iff k s.1).mp s.2
  have hIso := symShape_iso g s.1
  have hTree : (cellGraph (symShape g s.1)).IsTree := hIso.isTree_iff.mp
    ⟨hconn, cellGraph_acyclic htree⟩
  apply Finset.mem_filter.mpr
  refine ⟨norm_mem_fixed_of_tree k ((symShape_card g s.1).trans hcard) hTree, ?_⟩
  exact tree_translate (tree_symShape htree g) _

noncomputable instance eligibleAction (k : ℕ) : MulAction (DihedralGroup 4) (Eligible k) where
  smul g s := ⟨norm37 (symShape g s.1), normSym_mem g s⟩
  one_smul s := by
    apply Subtype.ext
    change norm37 (s.1.image id) = s.1
    simpa using fixed_shape_normalized (Finset.mem_filter.mp s.2).1
  mul_smul g h s := by
    apply Subtype.ext
    change norm37 (symShape (g*h) s.1) = norm37 (symShape g (norm37 (symShape h s.1)))
    rw [symShape_mul]
    change norm37 (symShape g (symShape h s.1)) =
      norm37 (symShape g (translate37 (offset37 (symShape h s.1)) (symShape h s.1)))
    rw [symShape_translate, norm_translate]
    have hn : s.1.Nonempty := Finset.card_pos.mp ((fixed_shape (Finset.mem_filter.mp s.2).1).1 ▸ Nat.succ_pos k)
    exact (hn.image _).image _

end PolyominoCount
