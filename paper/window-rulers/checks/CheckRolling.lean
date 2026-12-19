import RollingProduct
import RollingEdge
import RollingBudget

-- ClusterTag
#print axioms ClusterLabel.divided
#print axioms ClusterLabel.determines
#print axioms ClusterLabel.pair_hits
#print axioms ClusterLabel.shift_square
#print axioms ClusterLabel.recover

-- ClusterPairs
#print axioms ClusterLabel.separate
#print axioms ClusterLabel.diff_diff
#print axioms ClusterLabel.sum_diff
#print axioms ClusterLabel.diff_sum
#print axioms ClusterLabel.sum_sum
#print axioms ClusterLabel.pair_bound

-- ClusterBudget
#print axioms ClusterLabel.penalty_subset
#print axioms ClusterLabel.excess
#print axioms ClusterLabel.low_charge
#print axioms ClusterLabel.extend
#print axioms ClusterLabel.complete

-- RollingProduct
#print axioms Rolling.fibers
#print axioms Rolling.flatten
#print axioms Rolling.pick_modulus
#print axioms Rolling.product_bound

-- RollingEdge
#print axioms Rolling.unpack
#print axioms Rolling.block_digit
#print axioms Rolling.divided_val
#print axioms Rolling.cross_pair
#print axioms Rolling.two_values
#print axioms Rolling.scaled_collision

-- RollingBudget
#print axioms Rolling.local_sum
#print axioms Rolling.merged
#print axioms Rolling.simultaneous
